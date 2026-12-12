module

public import IntegrableSystems.Simplex.TGL2CharP.RatCast
public import IntegrableSystems.Simplex.TGL2CharP.Triangular

/-!
# Transporting rational witnesses of the triangular family to any characteristic

For the family `[[a, -(1 - a)], [0, d]] = [[a, a - 1], [0, d]]` (`γ = -1`):

* `tri_cast_of_cert`: a rational state `s` with a Boolean certificate `certB ok s = true`
  gives a witness in `K` (the image of `s` under `Rat.cast`) as soon as every natural number
  accepted by `ok` is nonzero in `K`. The certificate says that the eight local steps of the
  two rational paths have nonzero guard, that all coordinates of their inputs and outputs and
  the inverses of the guards have accepted denominators, and that some final coordinate
  differs with an accepted inverse of the difference. It is checked by kernel evaluation of
  exact rational arithmetic.

The transport goes through the subring of good rationals (`RatCast.lean`): the local equation
is six polynomial identities and the guard is a polynomial, both with integer coefficients.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2CharP

open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic

namespace Tri

section Map

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

/-- Apply a ring homomorphism to both coordinates of a label. -/
def mapL (l : R × R) : S × S := (f l.1, f l.2)

/-- The six upper-triangular entries of `A₁₂(u) A₁₃(v) A₂₃(w)`. -/
def lhs (γ : R) (q' : Triple (R × R)) : Fin 6 → R :=
  let au := q'.1.1; let du := q'.1.2; let av := q'.2.1.1; let dv := q'.2.1.2
  let aw := q'.2.2.1; let dw := q'.2.2.2
  ![au * av, γ * (1 - au) * aw, γ * (1 - au) * (γ * (1 - aw)) + au * (γ * (1 - av)) * dw,
    du * aw, du * (γ * (1 - aw)), dv * dw]

/-- The six upper-triangular entries of `A₂₃(z) A₁₃(y) A₁₂(x)`. -/
def rhs (γ : R) (q : Triple (R × R)) : Fin 6 → R :=
  let ax := q.1.1; let dx := q.1.2; let ay := q.2.1.1; let dy := q.2.1.2
  let az := q.2.2.1; let dz := q.2.2.2
  ![ay * ax, ay * (γ * (1 - ax)), γ * (1 - ay), az * dx, γ * (1 - az) * dy, dz * dy]

/-- The guard as a function of a triple. -/
def guardT (γ : R) (q : Triple (R × R)) : R :=
  guard γ q.1.1 q.1.2 q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2

theorem lhs_map (γ : R) (q' : Triple (R × R)) : lhs (f γ) (mapT (mapL f) q') = f ∘ lhs γ q' := by
  funext i
  fin_cases i <;> simp [lhs, mapL, mapT]

theorem rhs_map (γ : R) (q : Triple (R × R)) : rhs (f γ) (mapT (mapL f) q) = f ∘ rhs γ q := by
  funext i
  fin_cases i <;> simp [rhs, mapL, mapT]

theorem guardT_map (γ : R) (q : Triple (R × R)) :
    guardT (f γ) (mapT (mapL f) q) = f (guardT γ q) := by
  simp [guardT, TGL2Algebraic.guard, g1, g2, g3, g4, mapL, mapT]

end Map

section Cast

variable {K : Type*} [Field K]

theorem localEquation_iff_lhs (γ : K) (q q' : Triple (Label K)) :
    LocalEquation (block γ) q q' ↔ lhs γ q' = rhs γ q := by
  obtain ⟨⟨ax, dx⟩, ⟨ay, dy⟩, ⟨az, dz⟩⟩ := q
  obtain ⟨⟨au, du⟩, ⟨av, dv⟩, ⟨aw, dw⟩⟩ := q'
  rw [localEquation_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    funext i
    fin_cases i <;> simp [lhs, rhs, h1, h2, h3, h4, h5, h6]
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3, congrFun h 4, congrFun h 5⟩

variable (K) in
/-- The image of a rational label in `K`. -/
def castL (l : Label ℚ) : Label K := ((l.1 : K), (l.2 : K))

/-- A label with good coordinates. -/
def GoodL (K : Type*) [Field K] (l : Label ℚ) : Prop := Good K l.1 ∧ Good K l.2

/-- A triple of labels with good coordinates. -/
def GoodT (K : Type*) [Field K] (q : Triple (Label ℚ)) : Prop :=
  GoodL K q.1 ∧ GoodL K q.2.1 ∧ GoodL K q.2.2

/-- A good triple as a triple over the good subring. -/
def liftT (q : Triple (Label ℚ)) (h : GoodT K q) : Triple (goodSubring K × goodSubring K) :=
  ((⟨q.1.1, h.1.1⟩, ⟨q.1.2, h.1.2⟩), (⟨q.2.1.1, h.2.1.1⟩, ⟨q.2.1.2, h.2.1.2⟩),
    (⟨q.2.2.1, h.2.2.1⟩, ⟨q.2.2.2, h.2.2.2⟩))

theorem mapT_liftT_val (q : Triple (Label ℚ)) (h : GoodT K q) :
    mapT (mapL (goodSubring K).subtype) (liftT q h) = q := rfl

theorem mapT_liftT_cast (q : Triple (Label ℚ)) (h : GoodT K q) :
    mapT (mapL (goodCast K)) (liftT q h) = mapT (castL K) q := rfl

/-- The good element `-1` of the good subring. -/
def negOne : goodSubring K := -1

/-- One local step of the family `γ = -1` transported from `ℚ` to `K`. -/
theorem cast_step (q : Triple (Label ℚ)) (hq : GoodT K q) (hq' : GoodT K (localMap (-1) q))
    (hd : Domain (-1) q) (hg : Good K (guardT (-1) q)⁻¹) :
    Domain (-1) (mapT (castL K) q) ∧
      localMap (-1) (mapT (castL K) q) = mapT (castL K) (localMap (-1) q) := by
  set φ := (goodSubring K).subtype
  set ψ := goodCast K
  have hφ1 : φ (negOne (K := K)) = -1 := by simp [φ, negOne]
  have hψ1 : ψ (negOne (K := K)) = -1 := by simp [ψ, negOne]
  have hdom : Domain (-1) (mapT (castL K) q) := by
    have hg0 := (guardT negOne (liftT q hq)).2
    have hval : ((guardT negOne (liftT q hq) : goodSubring K) : ℚ) = guardT (-1) q := by
      have := guardT_map φ negOne (liftT q hq)
      rw [mapT_liftT_val, hφ1] at this
      exact this.symm
    have hne := cast_ne_zero_of_good (K := K) (hval ▸ hg0) (hval ▸ hg) (hval ▸ hd)
    have hK := guardT_map ψ negOne (liftT q hq)
    rw [mapT_liftT_cast, hψ1] at hK
    change guardT (-1) (mapT (castL K) q) ≠ 0
    rw [hK]
    simpa [ψ, hval] using hne
  refine ⟨hdom, ?_⟩
  have hloc : lhs (-1) (localMap (-1) q) = rhs (-1) q :=
    (localEquation_iff_lhs _ _ _).mp (localMap_spec (-1) q hd)
  have hR : lhs negOne (liftT (localMap (-1) q) hq') = rhs negOne (liftT q hq) := by
    funext i
    apply Subtype.val_injective
    have h1 := congrFun (lhs_map φ negOne (liftT (localMap (-1) q) hq')) i
    have h2 := congrFun (rhs_map φ negOne (liftT q hq)) i
    rw [mapT_liftT_val, hφ1] at h1 h2
    exact h1.symm.trans ((congrFun hloc i).trans h2)
  have hK : lhs (-1) (mapT (castL K) (localMap (-1) q)) = rhs (-1) (mapT (castL K) q) := by
    rw [← mapT_liftT_cast _ hq', ← mapT_liftT_cast _ hq, ← hψ1, lhs_map, rhs_map, hR]
  exact ((local_iff (neg_ne_zero.mpr one_ne_zero) _ hdom _).mp
    ((localEquation_iff_lhs _ _ _).mpr hK)).symm

/-- Two good labels with a good inverse of a nonzero coordinate difference have different
images. -/
theorem castL_ne {l l' : Label ℚ} (hl : GoodL K l) (hl' : GoodL K l')
    (h : (l.1 ≠ l'.1 ∧ Good K (l.1 - l'.1)⁻¹) ∨ (l.2 ≠ l'.2 ∧ Good K (l.2 - l'.2)⁻¹)) :
    castL K l ≠ castL K l' := by
  intro he
  simp only [castL, Prod.mk.injEq] at he
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact cast_ne_of_good hl.1 hl'.1 h2 h1 he.1
  · exact cast_ne_of_good hl.2 hl'.2 h2 h1 he.2

end Cast

section Cert

/-- An accepted denominator. -/
def goodB (ok : ℕ → Bool) (x : ℚ) : Bool := ok x.den

/-- Both coordinates of a label have accepted denominators. -/
def goodLB (ok : ℕ → Bool) (l : Label ℚ) : Bool := goodB ok l.1 && goodB ok l.2

/-- All coordinates of a triple have accepted denominators. -/
def goodTB (ok : ℕ → Bool) (q : Triple (Label ℚ)) : Bool :=
  goodLB ok q.1 && goodLB ok q.2.1 && goodLB ok q.2.2

/-- One local step of the rational path is regular and integral for `ok`. -/
def stepB (ok : ℕ → Bool) (q : Triple (Label ℚ)) : Bool :=
  decide (guardT (-1) q ≠ 0) && goodTB ok q && goodTB ok (localMap (-1) q) &&
    goodB ok (guardT (-1) q)⁻¹

/-- Two labels with accepted denominators differ in a coordinate with accepted inverse
difference. -/
def diffB (ok : ℕ → Bool) (l l' : Label ℚ) : Bool :=
  goodLB ok l && goodLB ok l' &&
    ((decide (l.1 ≠ l'.1) && goodB ok (l.1 - l'.1)⁻¹) ||
      (decide (l.2 ≠ l'.2) && goodB ok (l.2 - l'.2)⁻¹))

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
  exact ⟨hok _ h.1, hok _ h.2⟩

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
  rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, hok _ h2⟩
  · exact Or.inr ⟨h1, hok _ h2⟩

/-- **Transport of a certified rational witness** of the family `[[a, a - 1], [0, d]]`. -/
theorem tri_cast_of_cert (hok : ∀ d, ok d = true → ((d : ℕ) : K) ≠ 0)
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

end Tri

end IntegrableSystems.Simplex.TGL2CharP
