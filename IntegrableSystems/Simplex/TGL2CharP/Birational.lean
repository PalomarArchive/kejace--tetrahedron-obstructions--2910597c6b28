module

public import IntegrableSystems.Simplex.TGL2CharP.RatCast
public import IntegrableSystems.Simplex.TGL2Birational.Claim

/-!
# The birational family `[[b + c, b], [c, d]]` over an arbitrary field

`TGL2Birational/Family.lean` proves generic uniqueness of the output and of the input of the
local equation over every field; its characteristic-zero files evaluate one rational witness.
Here:

* `bir_not_birationalClaim_three`, `bir_not_algebraicClaim_three`: over an infinite field `K`,
  a state `s` whose eight local steps lie in `Domain` and whose two tetrahedron paths differ,
  together with one triple in `InvDomain`, refutes `BirationalClaim K 3` and
  `AlgebraicClaim K 3`. No assumption on the characteristic.
* `bir_cast_of_cert`: a rational state `s` together with a Boolean certificate
  `certB ok s q₀ = true` gives such data in `K` (the image of `s` under `Rat.cast`), as soon as
  every natural number accepted by `ok` is nonzero in `K`. The certificate says: the eight local
  steps of the two rational paths have nonzero guard, all coordinates of their inputs and
  outputs have accepted denominators, and so do the inverses of the guards; some final
  coordinate differs with an accepted inverse of the difference; and likewise for the inverse
  guard at `q₀`. It is checked by kernel evaluation of exact rational arithmetic.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2CharP

open MvPolynomial
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic (Generically AlgebraicClaim not_algebraicClaim_of
  pathsDomain_iff tripleEquiv)
open IntegrableSystems.Simplex.TGL2Birational

namespace Bir

section Map

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

/-- Apply a ring homomorphism to the nine entries. -/
def mapE (M : Entries R) : Entries S :=
  ⟨f M.m11, f M.m12, f M.m13, f M.m21, f M.m22, f M.m23, f M.m31, f M.m32, f M.m33⟩

/-- Apply a ring homomorphism to the three coordinates of a label. -/
def mapL (l : Label R) : Label S := (f l.1, f l.2.1, f l.2.2)

theorem reverse_map (q : Triple (Label R)) : reverse (mapT (mapL f) q) = mapE f (reverse q) := by
  obtain ⟨⟨b1, c1, d1⟩, ⟨b2, c2, d2⟩, ⟨b3, c3, d3⟩⟩ := q
  ext <;> simp [reverse, mapE, mapL, mapT]

theorem forward_map (q : Triple (Label R)) : forward (mapT (mapL f) q) = mapE f (forward q) := by
  obtain ⟨⟨b1, c1, d1⟩, ⟨b2, c2, d2⟩, ⟨b3, c3, d3⟩⟩ := q
  ext <;> simp [forward, mapE, mapL, mapT]

theorem tr_mapE (M : Entries R) : (mapE f M).tr = mapE f M.tr := rfl

theorem guard_mapE (M : Entries R) : (mapE f M).guard = f M.guard := by
  simp [Entries.guard, Entries.Q, Entries.N, Entries.G, Entries.S, Entries.P, Entries.E,
    Entries.Δ, Entries.det, mapE]

theorem mapE_injective (hf : Function.Injective f) : Function.Injective (mapE f) := by
  intro M N h
  simp only [mapE, Entries.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  ext
  exacts [hf h1, hf h2, hf h3, hf h4, hf h5, hf h6, hf h7, hf h8, hf h9]

end Map

section Cast

variable (K : Type*) [Field K]

/-- A label with good coordinates. -/
def GoodL (l : Label ℚ) : Prop := Good K l.1 ∧ Good K l.2.1 ∧ Good K l.2.2

/-- A triple of labels with good coordinates. -/
def GoodT (q : Triple (Label ℚ)) : Prop := GoodL K q.1 ∧ GoodL K q.2.1 ∧ GoodL K q.2.2

/-- The image of a rational label in `K`. -/
def castL (l : Label ℚ) : Label K := ((l.1 : K), (l.2.1 : K), (l.2.2 : K))

variable {K}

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

/-- One local step transported from `ℚ` to `K`. -/
theorem cast_step (q : Triple (Label ℚ)) (hq : GoodT K q) (hq' : GoodT K (localMap q))
    (hd : Domain q) (hg : Good K ((reverse q).guard)⁻¹) :
    Domain (mapT (castL K) q) ∧ localMap (mapT (castL K) q) = mapT (castL K) (localMap q) := by
  set φ := (goodSubring K).subtype
  set ψ := goodCast K
  have hφ : Function.Injective φ := Subtype.val_injective
  have hdom : Domain (mapT (castL K) q) := by
    have hg0 := ((reverse (liftT q hq)).guard).2
    have hval : (((reverse (liftT q hq)).guard : goodSubring K) : ℚ) = (reverse q).guard := by
      have := guard_mapE φ (reverse (liftT q hq))
      rw [← reverse_map, mapT_liftT_val] at this
      exact this.symm
    have hne := cast_ne_zero_of_good (K := K) (hval ▸ hg0) (hval ▸ hg) (hval ▸ hd)
    rw [Domain, ← mapT_liftT_cast q hq, reverse_map, guard_mapE]
    simpa [ψ, hval] using hne
  refine ⟨hdom, ?_⟩
  have hloc : forward (localMap q) = reverse q := (localEquation_iff _ _).mp (localMap_spec q hd)
  have hR : forward (liftT (localMap q) hq') = reverse (liftT q hq) := by
    apply mapE_injective φ hφ
    rw [← forward_map, ← reverse_map, mapT_liftT_val, mapT_liftT_val]
    exact hloc
  have hK : forward (mapT (castL K) (localMap q)) = reverse (mapT (castL K) q) := by
    rw [← mapT_liftT_cast _ hq', ← mapT_liftT_cast _ hq, forward_map, reverse_map, hR]
  exact ((local_iff _ hdom _).mp ((localEquation_iff _ _).mpr hK)).symm

/-- The inverse domain transported from `ℚ` to `K`. -/
theorem cast_invDomain (q : Triple (Label ℚ)) (hq : GoodT K q) (hd : InvDomain q)
    (hg : Good K ((forward q).tr.guard)⁻¹) : InvDomain (mapT (castL K) q) := by
  set φ := (goodSubring K).subtype
  have hg0 := ((forward (liftT q hq)).tr.guard).2
  have hval : (((forward (liftT q hq)).tr.guard : goodSubring K) : ℚ) = (forward q).tr.guard := by
    have := guard_mapE φ (forward (liftT q hq)).tr
    rw [← tr_mapE, ← forward_map, mapT_liftT_val] at this
    exact this.symm
  have hne := cast_ne_zero_of_good (K := K) (hval ▸ hg0) (hval ▸ hg) (hval ▸ hd)
  rw [InvDomain, ← mapT_liftT_cast q hq, forward_map, tr_mapE, guard_mapE]
  simpa [hval] using hne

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
  decide ((reverse q).guard ≠ 0) && goodTB ok q && goodTB ok (localMap q) &&
    goodB ok ((reverse q).guard)⁻¹

/-- Two labels with accepted denominators differ in a coordinate with accepted inverse
difference. -/
def diffB (ok : ℕ → Bool) (l l' : Label ℚ) : Bool :=
  goodLB ok l && goodLB ok l' &&
    ((decide (l.1 ≠ l'.1) && goodB ok (l.1 - l'.1)⁻¹) ||
      (decide (l.2.1 ≠ l'.2.1) && goodB ok (l.2.1 - l'.2.1)⁻¹) ||
      (decide (l.2.2 ≠ l'.2.2) && goodB ok (l.2.2 - l'.2.2)⁻¹))

/-- The rational triple `q₀` lies in the inverse domain, integrally for `ok`. -/
def invB (ok : ℕ → Bool) (q : Triple (Label ℚ)) : Bool :=
  decide ((forward q).tr.guard ≠ 0) && goodTB ok q && goodB ok ((forward q).tr.guard)⁻¹

/-- The certificate for a rational witness `s` and an inverse-domain triple `q₀`. -/
def certB (ok : ℕ → Bool) (s : State (Label ℚ)) (q₀ : Triple (Label ℚ)) : Bool :=
  (List.finRange 4).all (fun i ↦ stepB ok (leftInputs localMap s i) &&
    stepB ok (rightInputs localMap s i)) &&
  (List.finRange 6).any (fun k ↦ diffB ok (leftPath localMap s k) (rightPath localMap s k)) &&
  invB ok q₀

variable {K : Type*} [Field K] {ok : ℕ → Bool}

theorem good_of_goodB (hok : ∀ d, ok d = true → ((d : ℕ) : K) ≠ 0) {x : ℚ}
    (h : goodB ok x = true) : Good K x := hok _ h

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
    Domain (mapT (castL K) q) ∧ localMap (mapT (castL K) q) = mapT (castL K) (localMap q) := by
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

/-- **Transport of a certified rational witness.** If every natural number accepted by `ok` is
nonzero in `K` and the certificate holds, then the image of `s` in `K` is a witness: all eight
local steps lie in `Domain` and the two paths differ; and the image of `q₀` lies in
`InvDomain`. -/
theorem bir_cast_of_cert (hok : ∀ d, ok d = true → ((d : ℕ) : K) ≠ 0)
    (s : State (Label ℚ)) (q₀ : Triple (Label ℚ)) (h : certB ok s q₀ = true) :
    PathsDomain localMap Domain (castL K ∘ s) ∧
      leftPath localMap (castL K ∘ s) ≠ rightPath localMap (castL K ∘ s) ∧
      InvDomain (mapT (castL K) q₀) := by
  simp only [certB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_finRange,
    true_and] at h
  obtain ⟨⟨hsteps, k, hk⟩, hinv⟩ := h
  have hst : ∀ i, (Domain (mapT (castL K) (leftInputs localMap s i)) ∧
      localMap (mapT (castL K) (leftInputs localMap s i)) =
        mapT (castL K) (localMap (leftInputs localMap s i))) ∧
      (Domain (mapT (castL K) (rightInputs localMap s i)) ∧
      localMap (mapT (castL K) (rightInputs localMap s i)) =
        mapT (castL K) (localMap (rightInputs localMap s i))) := by
    intro i
    exact ⟨cast_step_of_stepB hok (hsteps i trivial).1,
      cast_step_of_stepB hok (hsteps i trivial).2⟩
  obtain ⟨hin, hl, hr⟩ := paths_comp (castL K) localMap localMap s
    (fun i ↦ ⟨(hst i).1.2, (hst i).2.2⟩)
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · rw [(hin i).1, (hin i).2]
    exact ⟨(hst i).1.1, (hst i).2.1⟩
  · rw [hl, hr]
    intro he
    exact castL_ne_of_diffB hok hk (congrFun he k)
  · simp only [invB, Bool.and_eq_true, decide_eq_true_eq] at hinv
    exact cast_invDomain q₀ (goodT_of_goodTB hok hinv.1.2) hinv.1.1 (hok _ hinv.2)

end Cert

section Claim

variable {K : Type*} [Field K]

/-- The coordinates of a state of labels `(b, c, d)`. -/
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

theorem generically_local_iff_of (x₀ : Fin 3 × Fin 3 → K) (h₀ : Domain (coordTriple x₀)) :
    Generically fun x : Fin 3 × Fin 3 → K ↦ ∀ q' : Triple (Label K),
      LocalEquation block (coordTriple x) q' ↔ q' = localMap (coordTriple x) :=
  ⟨guardPoly, fun h ↦ h₀ (by rw [← eval_guardPoly, h, map_zero]),
    fun x hx ↦ local_iff _ (by rw [Domain, ← eval_guardPoly]; exact hx)⟩

theorem generically_inverse_local_iff_of (x₀ : Fin 3 × Fin 3 → K)
    (h₀ : InvDomain (coordTriple x₀)) :
    Generically fun x : Fin 3 × Fin 3 → K ↦ ∀ q : Triple (Label K),
      LocalEquation block q (coordTriple x) ↔ q = invMap (coordTriple x) :=
  ⟨invGuardPoly, fun h ↦ h₀ (by rw [← eval_invGuardPoly, h, map_zero]),
    fun x hx ↦ inverse_local_iff _ (by rw [InvDomain, ← eval_invGuardPoly]; exact hx)⟩

theorem not_generically_tetrahedron_of [Infinite K] (s : State (Label K))
    (hdom : PathsDomain localMap Domain s) (hne : leftPath localMap s ≠ rightPath localMap s) :
    ¬ Generically fun x : Fin 6 × Fin 3 → K ↦
      leftPath localMap (coordState x) = rightPath localMap (coordState x) :=
  IntegrableSystems.Simplex.TGL2Algebraic.Generically.not_of_not
    (((rationalLocal (Fin 6 × Fin 3) K).nearAt_discrepancy (ratState_coordState (point s))
      (by rwa [coordState_point]) (by rwa [coordState_point])).generically.mono
        fun _ hx ↦ hx.2)

/-- **A witness refutes T-GL2-BIR on affine 3-space**, over any infinite field. -/
theorem bir_not_birationalClaim_three [Infinite K] (s : State (Label K))
    (hdom : PathsDomain localMap Domain s) (hne : leftPath localMap s ≠ rightPath localMap s)
    (q₀ : Triple (Label K)) (hq₀ : InvDomain q₀) : ¬ BirationalClaim K 3 := by
  have h₀ : Domain (coordTriple (input (readTriple s 0 1 2))) := by
    rw [coordTriple_input]
    exact ((pathsDomain_iff _ _ _).mp hdom).1.1
  have h₁ : InvDomain (coordTriple (input q₀)) := by rwa [coordTriple_input]
  exact not_birationalClaim_of (tripleEquiv K) (polyBlock K) polyBlock_det_ne_zero block
    evalBlock_polyBlock localMap invMap coordTriple coordState (fun _ ↦ rfl)
    (fun x ↦ by
      funext k i
      fin_cases i <;> rfl)
    (generically_local_iff_of _ h₀) (generically_inverse_local_iff_of _ h₁)
    (not_generically_tetrahedron_of s hdom hne)

/-- **The same witness refutes T-GL2-ALG on affine 3-space**, over any infinite field. -/
theorem bir_not_algebraicClaim_three [Infinite K] (s : State (Label K))
    (hdom : PathsDomain localMap Domain s) (hne : leftPath localMap s ≠ rightPath localMap s) :
    ¬ AlgebraicClaim K 3 := by
  have h₀ : Domain (coordTriple (input (readTriple s 0 1 2))) := by
    rw [coordTriple_input]
    exact ((pathsDomain_iff _ _ _).mp hdom).1.1
  exact not_algebraicClaim_of (tripleEquiv K) (polyBlock K) polyBlock_det_ne_zero block
    evalBlock_polyBlock localMap coordTriple coordState (fun _ ↦ rfl)
    (fun x ↦ by
      funext k i
      fin_cases i <;> rfl)
    (generically_local_iff_of _ h₀) (not_generically_tetrahedron_of s hdom hne)

end Claim

end Bir

end IntegrableSystems.Simplex.TGL2CharP
