module

public import IntegrableSystems.Simplex.GaugeClass4.NGlobal.Edges

/-!
# The global gauge lemma for the N-simplex matrix product, every `N`

`exists_tact_of_chain` converts a chain of diagonal insertions with trivial endpoints along the
lexicographic edge list into an element of the triangle torus `TGauge N K` (two scalars per
triangle, `GaugeClass3/NGauge/Torus.lean`): the running diagonal after a prefix `p` is
`cum g p`, where `g t` records its value at `t` after the edges `t.ab` and `t.ac`. With the chain
lemma of `Edges.lean` this gives:

* `gaugeLemmaOn_torus` (**global gauge lemma, every `N`**): on `OmegaN`, two tuples of supported
  invertible factors with the same canonical product lie in one orbit of `torusAction N K`.
* `omegaN_tact_iff`: `OmegaN` is gauge invariant; `omegaN_one`: it contains the identity tuple.
* The `N ≥ 4` criteria of `Torus.lean` without the gauge-lemma hypothesis:
  `isNSimplexMap_of_rightRigid'`, `isNSimplexMap_of_leftRigid'`,
  `isNSimplexMap_iff_torus_trivial'`, plus `endpoints_torus` and `injOn_of_rightRigid`.
* `gaugeLemmaOn_torus_four`: the case `N = 4` (ten factors, twenty-dimensional torus).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass4.NGlobal

open Matrix IntegrableSystems.Simplex.NSimplex IntegrableSystems.Simplex.GaugeClass3.NGauge

variable {N : ℕ} {K : Type*} [Field K]

theorem tact_apply (g : TGauge N K) (s : Edge N → Matrix (Tri N) (Tri N) K) (e : Edge N) :
    tact g s e = dg (lmul g e) * s e * dg (rmul g e) := rfl

/-- The edges up to and including `e`. -/
def upTo (e : Edge N) : List (Edge N) := (allEdges N).filter fun f ↦ decide (key f ≤ key e)

theorem upTo_eq {p q : List (Edge N)} {e : Edge N} (h : allEdges N = p ++ e :: q) :
    upTo e = p ++ [e] := by
  have hm := mem_iff_lexLt h
  have hq : ∀ f ∈ q, LexLt e f := by
    have hp := allEdges_pairwise (N := N)
    rw [h] at hp
    obtain ⟨-, hq', -⟩ := List.pairwise_append.1 hp
    exact (List.pairwise_cons.1 hq').1
  unfold upTo
  rw [h, List.filter_append, List.filter_eq_self.2 (fun f hf ↦ ?_),
    List.filter_cons_of_pos (by simp), List.filter_eq_nil_iff.2 (fun f hf ↦ ?_)]
  · have := key_lt (hq f hf)
    simp only [decide_eq_true_eq]
    omega
  · have := key_lt ((hm f).1 hf)
    simp only [decide_eq_true_eq]
    omega

/-- **From chains to the torus.** A chain with trivial endpoints along the lexicographic edge
list between two tuples of supported invertible factors is a torus element. -/
theorem exists_tact_of_chain {s s' : Edge N → Matrix (Tri N) (Tri N) K} (hs : GoodN s)
    (hs' : GoodN s') (h : Chain Contains (allEdges N) s s' 1 1) :
    ∃ g : TGauge N K, s' = tact g s := by
  classical
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : List (Edge N) → Matrix (Tri N) (Tri N) K,
      ∀ p, ρ p = (lprod p s)⁻¹ * lprod p s' := ⟨_, fun _ ↦ rfl⟩
  have hunit : ∀ p : List (Edge N), IsUnit (lprod p s).det := fun p ↦
    isUnit_iff_ne_zero.mpr (det_lprod_ne_zero fun e _ ↦ (hs e).2)
  have hρ : ∀ p q, allEdges N = p ++ q → ∃ G, ρ p = dg G := by
    intro p q hpq
    rw [hpq] at h
    obtain ⟨G, h1, -⟩ := chain_append.1 h
    refine ⟨G, ?_⟩
    have := chain_prod h1
    rw [dg_one, one_mul] at this
    rw [hρdef, this, ← mul_assoc, Matrix.nonsing_inv_mul _ (hunit p), one_mul]
  have hρall : ρ (allEdges N) = 1 := by
    have := chain_prod h
    simp only [dg_one, one_mul, mul_one] at this
    rw [hρdef, this, Matrix.nonsing_inv_mul _ (hunit _)]
  have hstep : ∀ p e, ρ (p ++ [e]) = (s e)⁻¹ * ρ p * s' e := by
    intro p e
    rw [hρdef, hρdef, lprod_append, lprod_append]
    simp only [lprod_cons, lprod_nil, mul_one, Matrix.mul_inv_rev, mul_assoc]
  have hoff : ∀ p e t, ¬ Contains e t → ρ (p ++ [e]) t t = ρ p t t := by
    intro p e t ht
    rw [hstep, mul_assoc, ((supported_iff.1 (hs e).1).inv (hs e).2).mul_apply_left ht,
      (supported_iff.1 (hs' e).1).mul_apply_right ht]
  have hconst : ∀ (t : Tri N) (r p : List (Edge N)), allEdges N = p ++ r →
      (∀ f ∈ r, ¬ Contains f t) → ρ p t t = 1 := by
    intro t r
    induction r with
    | nil =>
      intro p hp _
      rw [List.append_nil] at hp
      rw [← hp, hρall, Matrix.one_apply_eq]
    | cons f r ih =>
      intro p hp hr
      rw [← hoff p f t (hr f List.mem_cons_self)]
      exact ih (p ++ [f]) (by rw [hp]; simp) fun g hg ↦ hr g (List.mem_cons_of_mem f hg)
  have hρne : ∀ p q, allEdges N = p ++ q → ∀ t, ρ p t t ≠ 0 := by
    intro p q hpq t
    obtain ⟨G, hG⟩ := hρ p q hpq
    rw [hG]
    simp [dg]
  have hpre : ∀ e : Edge N, ∃ q, allEdges N = upTo e ++ q := by
    intro e
    obtain ⟨p, q, hpq⟩ := List.append_of_mem (mem_allEdges e)
    exact ⟨q, by rw [upTo_eq hpq, hpq]; simp⟩
  let g : TGauge N K := fun t ↦
    (Units.mk0 (ρ (upTo t.ab) t t) (hρne _ _ (hpre t.ab).choose_spec t),
      Units.mk0 (ρ (upTo t.ac) t t) (hρne _ _ (hpre t.ac).choose_spec t))
  have claim : ∀ p q, allEdges N = p ++ q → ∀ t, ρ p t t = (cum g p t : K) := by
    intro p
    induction p using List.reverseRecOn with
    | nil =>
      intro q _ t
      simp [hρdef, cum]
    | append_singleton p e ih =>
      intro q hq t
      have hq' : allEdges N = p ++ e :: q := by simpa using hq
      have hst := cum_step g hq' t
      have ih' := ih (e :: q) (by simpa using hq) t
      by_cases hc : Contains e t
      · rcases hc with rfl | rfl | rfl
        · have hl : lmul g t.ab t = 1 := by simp [lmul, t.ab_ne_ac, t.ab_ne_bc]
          have hr : rmul g t.ab t = (g t).1 := by simp [rmul]
          have h1 := hst.1 (Or.inl rfl)
          rw [hl, mul_one] at h1
          rw [← hst.2, h1, hl, hr]
          simp only [one_mul]
          rw [← upTo_eq hq']
          rfl
        · have hr : rmul g t.ac t = (g t).2 := by simp [rmul, t.ab_ne_ac.symm]
          have h1 := hst.1 (Or.inr (Or.inl rfl))
          rw [← hst.2, h1, hr, one_mul, ← upTo_eq hq']
          rfl
        · have hr : rmul g t.bc t = 1 := by simp [rmul, t.ab_ne_bc.symm, t.ac_ne_bc.symm]
          have h1 := hst.1 (Or.inr (Or.inr rfl))
          rw [← hst.2, h1, hr, one_mul, Units.val_one]
          refine hconst t q (p ++ [t.bc]) hq ?_
          intro f hf hft
          have hlt : LexLt t.bc f := by
            have hp := allEdges_pairwise (N := N)
            rw [hq'] at hp
            obtain ⟨-, hq'', -⟩ := List.pairwise_append.1 hp
            exact (List.pairwise_cons.1 hq'').1 f hf
          rcases hft with rfl | rfl | rfl
          · exact lexLt_asymm hlt t.lexLt_ab_bc
          · exact lexLt_asymm hlt t.lexLt_ac_bc
          · exact lexLt_irrefl _ hlt
      · rw [hoff p e t hc, ih', ← hst.2, lmul_of_not hc, rmul_of_not hc, mul_one, mul_one]
  have hdiag : ∀ p' q', allEdges N = p' ++ q' → ρ p' = dg (cum g p') := by
    intro p' q' h'
    obtain ⟨G, hG⟩ := hρ p' q' h'
    have hGc : G = cum g p' := funext fun t ↦ Units.ext (by
      have := claim p' q' h' t
      rw [hG] at this
      simpa [dg] using this)
    rw [hG, hGc]
  refine ⟨g, funext fun e ↦ ?_⟩
  obtain ⟨p, q, hpq⟩ := List.append_of_mem (mem_allEdges e)
  have h1 := hdiag p (e :: q) hpq
  have h2 := hdiag (p ++ [e]) q (by rw [hpq]; simp)
  have hst := hstep p e
  rw [h1, h2] at hst
  have hse : IsUnit (s e).det := isUnit_iff_ne_zero.mpr (hs e).2
  have key' : s' e = dg (cum g p)⁻¹ * s e * dg (cum g (p ++ [e])) := by
    rw [hst]
    calc s' e = dg (cum g p)⁻¹ * (s e * (s e)⁻¹) * dg (cum g p) * s' e := by
          rw [Matrix.mul_nonsing_inv _ hse, mul_one, dg_inv_mul, one_mul]
      _ = _ := by simp only [mul_assoc]
  rw [key', tact_apply]
  ext i j
  rw [sandwich_apply, sandwich_apply]
  have hst' := cum_step g hpq
  by_cases hij : Contains e i ∧ Contains e j
  · have hi := (hst' i).1 hij.1
    have hj := (hst' j).1 hij.2
    have hj2 := (hst' j).2
    rw [hj, one_mul] at hj2
    rw [← hj2, eq_inv_of_mul_eq_one_right hi, Pi.inv_apply]
  · have hsij : s e i j = (1 : Matrix (Tri N) (Tri N) K) i j := (hs e).1 i j hij
    rw [hsij]
    by_cases h' : i = j
    · subst h'
      have hci : ¬ Contains e i := fun hc ↦ hij ⟨hc, hc⟩
      have h3 := (hst' i).2
      rw [lmul_of_not hci, rmul_of_not hci, mul_one, mul_one] at h3
      rw [← h3, lmul_of_not hci, rmul_of_not hci]
      simp
    · simp [Matrix.one_apply_ne h']

theorem tupleProduct_eq_lprod {s : Edge N → Matrix (Tri N) (Tri N) K}
    (hs : ∀ e, Supported e (s e)) : tupleProduct blockProj s = lprod (allEdges N) s := by
  unfold tupleProduct lprod
  congr 1
  exact List.map_congr_left fun e _ ↦ blockProj_of_supported (hs e)

/-- **The global gauge lemma, every `N`.** Let `s` be a tuple of factors on the edges of the
complete graph on `0, …, N` (matrices on the triangles) in `OmegaN`: every factor supported on its
block and invertible, and for every triangle `t` the entries at `(t, t)` of `s t.ac`, `(s t.ac)⁻¹`,
`s t.bc`, `(s t.bc)⁻¹` nonzero. Every tuple `t` of supported invertible factors with the same
canonical product is `tact g s` for a torus element `g : TGauge N K`. -/
theorem gaugeLemmaOn_torus : GaugeLemmaOn (torusAction N K) OmegaN GoodN := by
  intro s t hs ht hp
  rw [tupleProduct_eq_lprod fun e ↦ (ht e).1, tupleProduct_eq_lprod hs.supported] at hp
  exact exists_tact_of_chain hs.goodN ht (chainLemma_allEdges s t hs (ht.goodOn _) hp)

/-- **The global gauge lemma at `N = 4`**: ten factors (`3 × 3` blocks on the ten triangles of
`K₅`), twenty-dimensional torus. -/
theorem gaugeLemmaOn_torus_four : GaugeLemmaOn (torusAction 4 K) OmegaN GoodN :=
  gaugeLemmaOn_torus

/-- At `N = 4` there are ten factors. -/
theorem length_allEdges_four : (allEdges 4).length = 10 := by decide

/-- At `N = 4` there are ten triangle coordinates, so the torus `TGauge 4 K` has dimension
`20 = 2 · C(5, 3)`. -/
theorem card_tri_four : Fintype.card (Tri 4) = 10 := by decide

/-! ### The region is gauge invariant and nonempty -/

theorem dg_inv_eq (u : Tri N → Kˣ) : (dg u)⁻¹ = dg u⁻¹ := Matrix.inv_eq_left_inv (dg_inv_mul u)

theorem tact_inv (g : TGauge N K) (s : Edge N → Matrix (Tri N) (Tri N) K) (e : Edge N) :
    (tact g s e)⁻¹ = dg (rmul g e)⁻¹ * (s e)⁻¹ * dg (lmul g e)⁻¹ := by
  rw [tact_apply, Matrix.mul_inv_rev, Matrix.mul_inv_rev, dg_inv_eq, dg_inv_eq, mul_assoc]

theorem omegaN_tact {s : Edge N → Matrix (Tri N) (Tri N) K} (hs : OmegaN s) (g : TGauge N K) :
    OmegaN (tact g s) := by
  refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [tact_apply]
    exact supported_iff.2 (suppOn_sandwich (supported_iff.1 (hs.supported e)) fun c hc ↦ by
      rw [lmul_of_not hc, rmul_of_not hc]; simp)
  · rw [tact_apply, det_mul, det_mul]
    exact mul_ne_zero (mul_ne_zero (det_dg_ne_zero _) (hs.det_ne e)) (det_dg_ne_zero _)
  · rw [tact_apply, sandwich_apply]
    exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) (hs.ac_ne t)) (Units.ne_zero _)
  · rw [tact_inv, sandwich_apply]
    exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) (hs.ac_inv_ne t)) (Units.ne_zero _)
  · rw [tact_apply, sandwich_apply]
    exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) (hs.bc_ne t)) (Units.ne_zero _)
  · rw [tact_inv, sandwich_apply]
    exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) (hs.bc_inv_ne t)) (Units.ne_zero _)

/-- `OmegaN` is a union of torus orbits. -/
theorem omegaN_tact_iff {s : Edge N → Matrix (Tri N) (Tri N) K} (g : TGauge N K) :
    OmegaN (tact g s) ↔ OmegaN s := by
  refine ⟨fun h ↦ ?_, fun h ↦ omegaN_tact h g⟩
  have := omegaN_tact h g⁻¹
  rwa [show tact g⁻¹ (tact g s) = s from (torusAction N K).act_inv_act g s] at this

/-- The identity tuple lies in `OmegaN`. -/
theorem omegaN_one : OmegaN (fun _ : Edge N ↦ (1 : Matrix (Tri N) (Tri N) K)) :=
  ⟨fun _ _ _ _ ↦ rfl, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp,
    fun _ ↦ by simp⟩

/-! ### The `N ≥ 4` criteria without the gauge-lemma hypothesis -/

variable {X : Type*} {A : Edge N → X → Matrix (Tri N) (Tri N) K}
  {R : (Fin N → X) → Fin N → X}

theorem goodN_blockLabels (hA : ∀ e a, Supported e (A e a) ∧ (A e a).det ≠ 0)
    (x : State N X) : GoodN (blockLabels A x) := fun e ↦ hA e (x e)

/-- **Endpoint relation, every `N`.** For a family of supported invertible blocks whose factors
are refactorized by `R` on its domain, the block labels of the two endpoints differ by a torus
element as soon as the left labels lie in `OmegaN`. -/
theorem endpoints_torus {domain : (Fin N → X) → Prop}
    (hA : ∀ e a, Supported e (A e a) ∧ (A e a).det ≠ 0)
    (hf : Refactorizes (factorOf blockProj A) R domain) (x : State N X)
    (hx : PathsDomain R domain x) (hΩ : OmegaN (blockLabels A (leftPath R x))) :
    ∃ g : TGauge N K, blockLabels A (rightPath R x) = tact g (blockLabels A (leftPath R x)) :=
  endpoints_gauge (torusAction N K) gaugeLemmaOn_torus (disjointCommute_blockProj A) hf x hx hΩ
    (goodN_blockLabels hA _)

/-- **Right-rigidity criterion, every `N`, unconditional on the gauge lemma.** -/
theorem isNSimplexMap_of_rightRigid' (h : LocalIff (factorOf blockProj A) R)
    (hA : ∀ e a, Supported e (A e a) ∧ (A e a).det ≠ 0)
    (hΩ : ∀ x, OmegaN (blockLabels A (leftPath R x))) (hR : RightRigid A) : IsNSimplexMap R :=
  isNSimplexMap_of_rightRigid gaugeLemmaOn_torus h hΩ (fun _ ↦ goodN_blockLabels hA _) hR

/-- **Left-rigidity criterion, every `N`, unconditional on the gauge lemma.** -/
theorem isNSimplexMap_of_leftRigid' (h : LocalIff (factorOf blockProj A) R)
    (hA : ∀ e a, Supported e (A e a) ∧ (A e a).det ≠ 0)
    (hΩ : ∀ x, OmegaN (blockLabels A (leftPath R x))) (hL : LeftRigid A) : IsNSimplexMap R :=
  isNSimplexMap_of_leftRigid gaugeLemmaOn_torus h hΩ (fun _ ↦ goodN_blockLabels hA _) hL

/-- **The torus criterion, every `N`.** -/
theorem isNSimplexMap_iff_torus_trivial' (h : LocalIff (factorOf blockProj A) R)
    (hA : ∀ e a, Supported e (A e a) ∧ (A e a).det ≠ 0)
    (hΩ : ∀ x, OmegaN (blockLabels A (leftPath R x))) :
    IsNSimplexMap R ↔ ∀ x (g : TGauge N K),
      blockLabels A (rightPath R x) = tact g (blockLabels A (leftPath R x)) → g = 1 :=
  isNSimplexMap_iff_torus_trivial gaugeLemmaOn_torus h hΩ (fun _ ↦ goodN_blockLabels hA _)
    fun e a ↦ (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hA e a).2)

/-- A one-sidedly rigid family with injective labels has injective canonical product on every set
of states whose labels lie in `OmegaN`. -/
theorem injOn_of_rightRigid (hA : ∀ e, Function.Injective (A e)) (hR : RightRigid A)
    (U : Set (State N X)) (hU : ∀ t ∈ U, OmegaN (blockLabels A t)) :
    Set.InjOn (canonicalProduct (factorOf blockProj A)) U :=
  injOn_of_gaugeRigid (torusAction N K) gaugeLemmaOn_torus hA (gaugeRigid_of_rightRigid hR) U hU
    fun t ht ↦ (hU t ht).goodN

theorem injOn_of_leftRigid (hA : ∀ e, Function.Injective (A e)) (hL : LeftRigid A)
    (U : Set (State N X)) (hU : ∀ t ∈ U, OmegaN (blockLabels A t)) :
    Set.InjOn (canonicalProduct (factorOf blockProj A)) U :=
  injOn_of_gaugeRigid (torusAction N K) gaugeLemmaOn_torus hA (gaugeRigid_of_leftRigid hL) U hU
    fun t ht ↦ (hU t ht).goodN

end IntegrableSystems.Simplex.GaugeClass4.NGlobal
