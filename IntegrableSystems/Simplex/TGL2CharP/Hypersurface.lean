module

public import IntegrableSystems.Simplex.TGL2CharP.RatCast
public import IntegrableSystems.Simplex.TGL2Algebraic.Claim

/-!
# The hypersurface family `[[a, γ (1 - a)], [c, d]]` over an arbitrary field

`TGL2Algebraic/HypersurfaceSlice.lean` proves generic local uniqueness over every field; its
characteristic-zero files evaluate one rational witness. Here:

* `hyp_not_algebraicClaim_three`: over an infinite field `K`, a state `s` whose eight local
  steps lie in `Domain γ` and whose tetrahedron paths differ refutes `AlgebraicClaim K 3`,
  with the polynomial family `hypBlock γ = [[a, γ (1 - a)], [c, d]]`. The guard contains the
  factor `γ`, so `γ ≠ 0` follows from the witness.
* `hyp_cast_of_cert`: a rational state with a Boolean certificate `certB ok s = true` gives
  such a state in `K` for `γ = -1`, as soon as every natural number accepted by `ok` is nonzero
  in `K` (same certificate as for the other families).

Characteristics `2` and `3` are not covered in Lean for this family. Exact computer-algebra
evidence (`scripts/cas/tgl2_charp/`, discovery data only): in characteristic `2` the family
with `γ = -1 = 1` satisfied the tetrahedron equation at every regular random state over
`GF(2^k)`, `k ≤ 6`, so it is probably not a counterexample there; with `γ` outside `GF(2)` it
fails the tetrahedron equation. In characteristic `3` it fails the tetrahedron equation over
`GF(9)`, `GF(27)`, `GF(81)`, `GF(729)`, but no witness in `GF(3)` was found, and the smallest
curve witnesses found over `𝔽₃(t)` lead to certificates too large to state here. Affine
3-space in characteristics `2` and `3` is covered by the birational family instead
(`Claim.lean`).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2CharP

open MvPolynomial
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic (Generically AlgebraicClaim not_algebraicClaim_of
  pathsDomain_iff tripleEquiv evalBlock)
open IntegrableSystems.Simplex.TGL2Algebraic.Hypersurface

namespace Hyp

section Map

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

/-- Apply a ring homomorphism to the nine entries. -/
def mapE (M : Entries R) : Entries S :=
  ⟨f M.m11, f M.m12, f M.m13, f M.m21, f M.m22, f M.m23, f M.m31, f M.m32, f M.m33⟩

/-- Apply a ring homomorphism to the three coordinates of a label. -/
def mapL (l : Label R) : Label S := (f l.1, f l.2.1, f l.2.2)

theorem reverse_map (γ : R) (q : Triple (Label R)) :
    reverse (f γ) (mapT (mapL f) q) = mapE f (reverse γ q) := by
  obtain ⟨⟨b1, c1, d1⟩, ⟨b2, c2, d2⟩, ⟨b3, c3, d3⟩⟩ := q
  ext <;> simp [reverse, mapE, mapL, mapT]

theorem forward_map (γ : R) (q : Triple (Label R)) :
    forward (f γ) (mapT (mapL f) q) = mapE f (forward γ q) := by
  obtain ⟨⟨b1, c1, d1⟩, ⟨b2, c2, d2⟩, ⟨b3, c3, d3⟩⟩ := q
  ext <;> simp [forward, mapE, mapL, mapT]

theorem guard_mapE (γ : R) (M : Entries R) : (mapE f M).guard (f γ) = f (M.guard γ) := by
  simp [Entries.guard, Entries.F3, Entries.F2, Entries.F1, Entries.G, Entries.E, Entries.Δ,
    Entries.N, Entries.P, mapE]

theorem mapE_injective (hf : Function.Injective f) : Function.Injective (mapE f) := by
  intro M N h
  simp only [mapE, Entries.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  ext
  exacts [hf h1, hf h2, hf h3, hf h4, hf h5, hf h6, hf h7, hf h8, hf h9]

end Map

section Cast

variable {K : Type*} [Field K]

variable (K) in
/-- The image of a rational label in `K`. -/
def castL (l : Label ℚ) : Label K := ((l.1 : K), (l.2.1 : K), (l.2.2 : K))

/-- A label with good coordinates. -/
def GoodL (K : Type*) [Field K] (l : Label ℚ) : Prop :=
  Good K l.1 ∧ Good K l.2.1 ∧ Good K l.2.2

/-- A triple of labels with good coordinates. -/
def GoodT (K : Type*) [Field K] (q : Triple (Label ℚ)) : Prop :=
  GoodL K q.1 ∧ GoodL K q.2.1 ∧ GoodL K q.2.2

/-- A good label as a label over the good subring. -/
def liftL (l : Label ℚ) (h : GoodL K l) : Label (goodSubring K) :=
  (⟨l.1, h.1⟩, ⟨l.2.1, h.2.1⟩, ⟨l.2.2, h.2.2⟩)

/-- A good triple as a triple over the good subring. -/
def liftT (q : Triple (Label ℚ)) (h : GoodT K q) : Triple (Label (goodSubring K)) :=
  (liftL q.1 h.1, liftL q.2.1 h.2.1, liftL q.2.2 h.2.2)

theorem mapT_liftT_val (q : Triple (Label ℚ)) (h : GoodT K q) :
    mapT (mapL (goodSubring K).subtype) (liftT q h) = q := rfl

theorem mapT_liftT_cast (q : Triple (Label ℚ)) (h : GoodT K q) :
    mapT (mapL (goodCast K)) (liftT q h) = mapT (castL K) q := rfl

/-- The element `-1` of the good subring. -/
def negOne : goodSubring K := -1

/-- One local step of the family `γ = -1` transported from `ℚ` to `K`. -/
theorem cast_step (q : Triple (Label ℚ)) (hq : GoodT K q) (hq' : GoodT K (localMap (-1) q))
    (hd : Domain (-1) q) (hg : Good K ((reverse (-1) q).guard (-1))⁻¹) :
    Domain (-1) (mapT (castL K) q) ∧
      localMap (-1) (mapT (castL K) q) = mapT (castL K) (localMap (-1) q) := by
  set φ := (goodSubring K).subtype
  set ψ := goodCast K
  have hφ : Function.Injective φ := Subtype.val_injective
  have hφ1 : φ (negOne (K := K)) = -1 := by simp [φ, negOne]
  have hψ1 : ψ (negOne (K := K)) = -1 := by simp [ψ, negOne]
  have hdom : Domain (-1) (mapT (castL K) q) := by
    have hg0 := ((reverse negOne (liftT q hq)).guard negOne).2
    have hval : (((reverse negOne (liftT q hq)).guard negOne : goodSubring K) : ℚ) =
        (reverse (-1) q).guard (-1) := by
      have := guard_mapE φ negOne (reverse negOne (liftT q hq))
      rw [← reverse_map, mapT_liftT_val, hφ1] at this
      exact this.symm
    have hne := cast_ne_zero_of_good (K := K) (hval ▸ hg0) (hval ▸ hg) (hval ▸ hd)
    have hK := guard_mapE ψ negOne (reverse negOne (liftT q hq))
    rw [← reverse_map, mapT_liftT_cast, hψ1] at hK
    rw [Domain, hK]
    simpa [ψ, hval] using hne
  refine ⟨hdom, ?_⟩
  have hloc : forward (-1) (localMap (-1) q) = reverse (-1) q :=
    (localEquation_iff _ _ _).mp (localMap_spec (-1) q hd)
  have hR : forward negOne (liftT (localMap (-1) q) hq') = reverse negOne (liftT q hq) := by
    apply mapE_injective φ hφ
    rw [← forward_map, ← reverse_map, mapT_liftT_val, mapT_liftT_val, hφ1]
    exact hloc
  have hK : forward (-1) (mapT (castL K) (localMap (-1) q)) = reverse (-1) (mapT (castL K) q) := by
    rw [← mapT_liftT_cast _ hq', ← mapT_liftT_cast _ hq, ← hψ1, forward_map, reverse_map, hR]
  exact ((local_iff _ _ hdom _).mp ((localEquation_iff _ _ _).mpr hK)).symm

/-- Two good labels with a good inverse of a nonzero coordinate difference have different
images. -/
theorem castL_ne {l l' : Label ℚ} (hl : GoodL K l) (hl' : GoodL K l')
    (h : (l.1 ≠ l'.1 ∧ Good K (l.1 - l'.1)⁻¹) ∨ (l.2.1 ≠ l'.2.1 ∧ Good K (l.2.1 - l'.2.1)⁻¹) ∨
      (l.2.2 ≠ l'.2.2 ∧ Good K (l.2.2 - l'.2.2)⁻¹)) : castL K l ≠ castL K l' := by
  intro he
  simp only [castL, Prod.mk.injEq] at he
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact cast_ne_of_good hl.1 hl'.1 h2 h1 he.1
  · exact cast_ne_of_good hl.2.1 hl'.2.1 h2 h1 he.2.1
  · exact cast_ne_of_good hl.2.2 hl'.2.2 h2 h1 he.2.2

end Cast

section Cert

/-- An accepted denominator. -/
def goodB (ok : ℕ → Bool) (x : ℚ) : Bool := ok x.den

/-- All coordinates of a label have accepted denominators. -/
def goodLB (ok : ℕ → Bool) (l : Label ℚ) : Bool := goodB ok l.1 && goodB ok l.2.1 && goodB ok l.2.2

/-- All coordinates of a triple have accepted denominators. -/
def goodTB (ok : ℕ → Bool) (q : Triple (Label ℚ)) : Bool :=
  goodLB ok q.1 && goodLB ok q.2.1 && goodLB ok q.2.2

/-- One local step of the rational path is regular and integral for `ok`. -/
def stepB (ok : ℕ → Bool) (q : Triple (Label ℚ)) : Bool :=
  decide ((reverse (-1) q).guard (-1) ≠ 0) && goodTB ok q && goodTB ok (localMap (-1) q) &&
    goodB ok ((reverse (-1) q).guard (-1))⁻¹

/-- Two labels with accepted denominators differ in a coordinate with accepted inverse
difference. -/
def diffB (ok : ℕ → Bool) (l l' : Label ℚ) : Bool :=
  goodLB ok l && goodLB ok l' &&
    ((decide (l.1 ≠ l'.1) && goodB ok (l.1 - l'.1)⁻¹) ||
      (decide (l.2.1 ≠ l'.2.1) && goodB ok (l.2.1 - l'.2.1)⁻¹) ||
      (decide (l.2.2 ≠ l'.2.2) && goodB ok (l.2.2 - l'.2.2)⁻¹))

/-- The certificate for a rational witness `s` of the family `γ = -1`. -/
def certB (ok : ℕ → Bool) (s : State (Label ℚ)) : Bool :=
  (List.finRange 4).all (fun i ↦ stepB ok (leftInputs (localMap (-1)) s i) &&
    stepB ok (rightInputs (localMap (-1)) s i)) &&
  (List.finRange 6).any (fun k ↦
    diffB ok (leftPath (localMap (-1)) s k) (rightPath (localMap (-1)) s k))

variable {K : Type*} [Field K] {ok : ℕ → Bool}

theorem goodL_of_goodLB (hok : ∀ d, ok d = true → ((d : ℕ) : K) ≠ 0) {l : Label ℚ}
    (h : goodLB ok l = true) : GoodL K l := by
  simp only [goodLB, Bool.and_eq_true] at h
  exact ⟨hok _ h.1.1, hok _ h.1.2, hok _ h.2⟩

theorem goodT_of_goodTB (hok : ∀ d, ok d = true → ((d : ℕ) : K) ≠ 0) {q : Triple (Label ℚ)}
    (h : goodTB ok q = true) : GoodT K q := by
  simp only [goodTB, Bool.and_eq_true] at h
  exact ⟨goodL_of_goodLB hok h.1.1, goodL_of_goodLB hok h.1.2, goodL_of_goodLB hok h.2⟩

theorem cast_step_of_stepB (hok : ∀ d, ok d = true → ((d : ℕ) : K) ≠ 0) {q : Triple (Label ℚ)}
    (h : stepB ok q = true) :
    Domain (-1) (mapT (castL K) q) ∧
      localMap (-1) (mapT (castL K) q) = mapT (castL K) (localMap (-1) q) := by
  simp only [stepB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact cast_step q (goodT_of_goodTB hok h.1.1.2) (goodT_of_goodTB hok h.1.2) h.1.1.1
    (hok _ h.2)

theorem castL_ne_of_diffB (hok : ∀ d, ok d = true → ((d : ℕ) : K) ≠ 0) {l l' : Label ℚ}
    (h : diffB ok l l' = true) : castL K l ≠ castL K l' := by
  simp only [diffB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  refine castL_ne (goodL_of_goodLB hok h.1.1) (goodL_of_goodLB hok h.1.2) ?_
  rcases h.2 with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, hok _ h2⟩
  · exact Or.inr (Or.inl ⟨h1, hok _ h2⟩)
  · exact Or.inr (Or.inr ⟨h1, hok _ h2⟩)

/-- **Transport of a certified rational witness** of the family `[[a, a - 1], [c, d]]`. -/
theorem hyp_cast_of_cert (hok : ∀ d, ok d = true → ((d : ℕ) : K) ≠ 0)
    (s : State (Label ℚ)) (h : certB ok s = true) :
    PathsDomain (localMap (-1)) (Domain (-1)) (castL K ∘ s) ∧
      leftPath (localMap (-1)) (castL K ∘ s) ≠ rightPath (localMap (-1)) (castL K ∘ s) := by
  simp only [certB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_finRange,
    true_and] at h
  obtain ⟨hsteps, k, hk⟩ := h
  have hst := fun i ↦ And.intro (cast_step_of_stepB (K := K) hok (hsteps i trivial).1)
    (cast_step_of_stepB (K := K) hok (hsteps i trivial).2)
  obtain ⟨hin, hl, hr⟩ := paths_comp (castL K) (localMap (-1)) (localMap (-1)) s
    (fun i ↦ ⟨(hst i).1.2, (hst i).2.2⟩)
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [(hin i).1, (hin i).2]
    exact ⟨(hst i).1.1, (hst i).2.1⟩
  · rw [hl, hr]
    intro he
    exact castL_ne_of_diffB hok hk (congrFun he k)

end Cert

section Claim

variable {K : Type*} [Field K]

/-- The polynomial family `[[a, γ (1 - a)], [c, d]]` in the coordinates `a = X 0`, `c = X 1`,
`d = X 2`. -/
noncomputable def hypBlock (γ : K) : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3) K) :=
  !![X 0, C γ * (1 - X 0); X 1, X 2]

theorem hypBlock_det_ne_zero (γ : K) : (hypBlock γ).det ≠ 0 := by
  intro h
  have he := congrArg (eval (![1, 0, 1] : Fin 3 → K)) h
  simp [hypBlock, Matrix.det_fin_two] at he

theorem evalBlock_hypBlock (γ : K) (v : Fin 3 → K) :
    evalBlock (hypBlock γ) v = block γ (tripleEquiv K v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [evalBlock, hypBlock, block]

/-- The coordinates of a state of labels `(a, c, d)`. -/
def point (s : State (Label K)) : Fin 6 × Fin 3 → K := fun i ↦
  if i.2 = 0 then (s i.1).1 else if i.2 = 1 then (s i.1).2.1 else (s i.1).2.2

omit [Field K] in
theorem coordState_point (s : State (Label K)) : coordState (point s) = s := by
  funext k
  simp [coordState, labelOf, point]

/-- The coordinates of a triple of labels. -/
def input (q : Triple (Label K)) : Fin 3 × Fin 3 → K := fun i ↦
  if i.2 = 0 then (![q.1, q.2.1, q.2.2] i.1).1
  else if i.2 = 1 then (![q.1, q.2.1, q.2.2] i.1).2.1 else (![q.1, q.2.1, q.2.2] i.1).2.2

omit [Field K] in
theorem coordTriple_input (q : Triple (Label K)) : coordTriple (input q) = q := by
  simp [coordTriple, labelOf, input]

/-- **A witness refutes T-GL2-ALG on affine 3-space** with the hypersurface family, over any
infinite field. -/
theorem hyp_not_algebraicClaim_three [Infinite K] (γ : K) (s : State (Label K))
    (hdom : PathsDomain (localMap γ) (Domain γ) s)
    (hne : leftPath (localMap γ) s ≠ rightPath (localMap γ) s) : ¬ AlgebraicClaim K 3 := by
  have h₀ : Domain γ (coordTriple (input (readTriple s 0 1 2))) := by
    rw [coordTriple_input]
    exact ((pathsDomain_iff _ _ _).mp hdom).1.1
  have hloc : Generically fun x : Fin 3 × Fin 3 → K ↦ ∀ q' : Triple (Label K),
      LocalEquation (block γ) (coordTriple x) q' ↔ q' = localMap γ (coordTriple x) :=
    ⟨guardPoly γ, fun h ↦ (domain_coordTriple_iff γ _).mp h₀ (by rw [h, map_zero]),
      fun x hx ↦ local_iff γ _ ((domain_coordTriple_iff γ x).mpr hx)⟩
  exact not_algebraicClaim_of (tripleEquiv K) (hypBlock γ) (hypBlock_det_ne_zero γ) (block γ)
    (evalBlock_hypBlock γ) (localMap γ) coordTriple coordState (fun _ ↦ rfl)
    (fun x ↦ by
      funext k i
      fin_cases i <;> rfl)
    hloc
    (IntegrableSystems.Simplex.TGL2Algebraic.Generically.not_of_not
      (((rationalLocal (Fin 6 × Fin 3) γ).nearAt_discrepancy (ratState_coordState γ (point s))
        (by rwa [coordState_point]) (by rwa [coordState_point])).generically.mono
          fun _ hx ↦ hx.2))

end Claim

end Hyp

end IntegrableSystems.Simplex.TGL2CharP
