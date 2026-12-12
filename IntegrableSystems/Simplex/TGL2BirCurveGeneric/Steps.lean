module

public import IntegrableSystems.Simplex.TGL2BirCurveGeneric.Dominance
public import IntegrableSystems.Simplex.TGL2BirCurveGeneric.LocalStar
public import IntegrableSystems.Simplex.TGL2Algebraic.Claim

/-!
# The eight local steps of the tetrahedron paths stay generic along dominant steps

States of labels in affine `n`-space have coordinates `Fin 6 × Fin n → K` (`stateOf`,
`coordsOf`). A local update `onTriple R i j k` becomes a map `stepC R i j k` of coordinate
spaces. If the four step maps of the two paths are dominant (`Dominant`, `Dominance.lean`),
then

* `generically_pathsDomain`: for every generic set `G` of triples, the eight inputs of the
  two paths at a generic state lie in `G`;
* `generically_rightPath`: a generic property of labels holds at every endpoint label of the
  right path at a generic state.

With the state-level star recovery of `LocalStar.lean` this gives the generic tetrahedron
equation (`generically_tetrahedron_of_last_star`, `generically_tetrahedron_of_first_star`):
the local iff is assumed only for generic input, exactly as in
`TGL2Birational.BirationalClaim`, and dominance of the four step maps is the extra hypothesis.

`onTriple_onTriple` and `onTriple_apply` are the bookkeeping lemmas used to verify dominance
through `dominant_of_rightInverse`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2BirCurveGeneric

open MvPolynomial Matrix
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic (Generically stateOf tripleOf pathsDomain_iff)

section Supported

variable {X : Type*}

theorem onTriple_apply (R : Triple X → Triple X) (i j k m : Fin 6) (s : State X) :
    onTriple R i j k s m =
      if m = k then (R (readTriple s i j k)).2.2 else if m = j then (R (readTriple s i j k)).2.1
        else if m = i then (R (readTriple s i j k)).1 else s m := by
  simp only [onTriple, Function.update_apply]

/-- A supported update undoes another one on the same distinct coordinates when the triple
maps are inverse at the given input. -/
theorem onTriple_onTriple (R R' : Triple X → Triple X) (i j k : Fin 6) (s : State X)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : R (R' (readTriple s i j k)) = readTriple s i j k) :
    onTriple R i j k (onTriple R' i j k s) = s := by
  have hr := onTriple_read R' i j k s hij hik hjk
  funext m
  rw [onTriple_apply, hr, h]
  by_cases hmk : m = k
  · subst hmk; simp [readTriple]
  · by_cases hmj : m = j
    · subst hmj; simp [readTriple, hmk]
    · by_cases hmi : m = i
      · subst hmi; simp [readTriple, hmk, hmj]
      · simp [hmk, hmj, hmi, onTriple_of_ne R' i j k m s hmi hmj hmk]

end Supported

variable {K : Type*} [Field K] {n : ℕ}

/-- The coordinates of a state of labels in affine `n`-space. -/
def coordsOf (s : State (Fin n → K)) : Fin 6 × Fin n → K := fun p ↦ s p.1 p.2

/-- A supported local update, as a map of coordinate spaces. -/
def stepC (R : Triple (Fin n → K) → Triple (Fin n → K)) (i j k : Fin 6)
    (x : Fin 6 × Fin n → K) : Fin 6 × Fin n → K :=
  coordsOf (onTriple R i j k (stateOf x))

/-- The coordinates of the triangle `(i, j, k)` inside the coordinates of a state. -/
def triEmb (i j k : Fin 6) (p : Fin 3 × Fin n) : Fin 6 × Fin n := (![i, j, k] p.1, p.2)

theorem triEmb_injective {i j k : Fin 6} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Function.Injective (triEmb (n := n) i j k) := by
  rintro ⟨a, l⟩ ⟨b, l'⟩ h
  simp only [triEmb, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  fin_cases a <;> fin_cases b <;> simp_all [eq_comm]

omit [Field K] in
theorem readTriple_stateOf (i j k : Fin 6) (x : Fin 6 × Fin n → K) :
    readTriple (stateOf x) i j k = tripleOf (x ∘ triEmb i j k) := rfl

/-- The label in slot `m` of a state, as an injective renaming of coordinates. -/
def slotEmb (m : Fin 6) (l : Fin n) : Fin 6 × Fin n := (m, l)

theorem slotEmb_injective (m : Fin 6) : Function.Injective (slotEmb (n := n) m) :=
  fun _ _ h ↦ (Prod.mk.inj h).2

variable (R : Triple (Fin n → K) → Triple (Fin n → K))

/-- The four step maps of the two paths are dominant. -/
structure DominantSteps : Prop where
  s123 : Dominant (stepC R 0 1 2)
  s124 : Dominant (stepC R 0 3 4)
  s134 : Dominant (stepC R 1 3 5)
  s234 : Dominant (stepC R 2 4 5)

omit [Field K] in
theorem stateOf_stepC (i j k : Fin 6) (x : Fin 6 × Fin n → K) :
    stateOf (stepC R i j k x) = onTriple R i j k (stateOf x) := rfl

omit [Field K] in
theorem leftPath_stateOf (x : Fin 6 × Fin n → K) :
    leftPath R (stateOf x) =
      stateOf (stepC R 2 4 5 (stepC R 1 3 5 (stepC R 0 3 4 (stepC R 0 1 2 x)))) := rfl

omit [Field K] in
theorem rightPath_stateOf (x : Fin 6 × Fin n → K) :
    rightPath R (stateOf x) =
      stateOf (stepC R 0 1 2 (stepC R 0 3 4 (stepC R 1 3 5 (stepC R 2 4 5 x)))) := rfl

variable {R}

/-- A generic property of input triples holds at the triangle `(i, j, k)` after a dominant
map. -/
theorem generically_triangle {Φ : (Fin 6 × Fin n → K) → (Fin 6 × Fin n → K)}
    (hΦ : Dominant Φ) {G : Triple (Fin n → K) → Prop}
    (hG : Generically fun y : Fin 3 × Fin n → K ↦ G (tripleOf y)) {i j k : Fin 6}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Generically fun x ↦ G (readTriple (stateOf (Φ x)) i j k) :=
  generically_comp hΦ (generically_comp_injective _ (triEmb_injective hij hik hjk) hG)

/-- **The eight inputs stay generic.** -/
theorem generically_pathsDomain (hR : DominantSteps R) {G : Triple (Fin n → K) → Prop}
    (hG : Generically fun y : Fin 3 × Fin n → K ↦ G (tripleOf y)) :
    Generically fun x ↦ PathsDomain R G (stateOf x) := by
  have l1 := generically_triangle Dominant.id hG (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide)
  have l2 := generically_triangle hR.s123 hG (i := 0) (j := 3) (k := 4)
    (by decide) (by decide) (by decide)
  have l3 := generically_triangle (hR.s123.comp hR.s124) hG (i := 1) (j := 3) (k := 5)
    (by decide) (by decide) (by decide)
  have l4 := generically_triangle ((hR.s123.comp hR.s124).comp hR.s134) hG (i := 2) (j := 4)
    (k := 5) (by decide) (by decide) (by decide)
  have r1 := generically_triangle Dominant.id hG (i := 2) (j := 4) (k := 5)
    (by decide) (by decide) (by decide)
  have r2 := generically_triangle hR.s234 hG (i := 1) (j := 3) (k := 5)
    (by decide) (by decide) (by decide)
  have r3 := generically_triangle (hR.s234.comp hR.s134) hG (i := 0) (j := 3) (k := 4)
    (by decide) (by decide) (by decide)
  have r4 := generically_triangle ((hR.s234.comp hR.s134).comp hR.s124) hG (i := 0) (j := 1)
    (k := 2) (by decide) (by decide) (by decide)
  refine ((l1.and (l2.and (l3.and l4))).and (r1.and (r2.and (r3.and r4)))).mono
    fun x hx ↦ (pathsDomain_iff _ _ _).mpr ?_
  exact hx

/-- **The endpoint labels of the right path stay generic.** -/
theorem generically_rightPath (hR : DominantSteps R) {Q : (Fin n → K) → Prop}
    (hQ : Generically Q) : Generically fun x ↦ ∀ m, Q (rightPath R (stateOf x) m) := by
  have hΦ := ((hR.s234.comp hR.s134).comp hR.s124).comp hR.s123
  have h (m : Fin 6) : Generically fun x ↦ Q (rightPath R (stateOf x) m) :=
    generically_comp hΦ (generically_comp_injective _ (slotEmb_injective m) hQ)
  refine ((h 0).and ((h 1).and ((h 2).and ((h 3).and ((h 4).and (h 5)))))).mono
    fun x hx m ↦ ?_
  fin_cases m
  exacts [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2]

variable (A : (Fin n → K) → Matrix (Fin 2) (Fin 2) K)

/-- **Generic last-star recovery.** If the original local equation has generically exactly the
output `R`, the four step maps of `R` are dominant, the lower-right entry never vanishes, the
lower-left entry separates labels, and the blocks are generically invertible, then the
tetrahedron equation holds at a generic state. -/
theorem generically_tetrahedron_of_last_star (hR : DominantSteps R)
    (hloc : Generically fun y : Fin 3 × Fin n → K ↦
      ∀ q', LocalEquation A (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hd : ∀ p, A p 1 1 ≠ 0) (hc : ∀ p p', A p 1 0 = A p' 1 0 → p = p')
    (hdet : Generically fun p : Fin n → K ↦ (A p).det ≠ 0) :
    Generically fun x : Fin 6 × Fin n → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) :=
  ((generically_pathsDomain hR hloc).and (generically_rightPath hR hdet)).mono fun x hx ↦
    paths_eq_of_last_star A R (fun q ↦ ∀ q', LocalEquation A q q' ↔ q' = R q)
      (fun _ hq ↦ hq) hd hc (stateOf x) hx.1 hx.2

/-- **Generic first-star recovery.** As `generically_tetrahedron_of_last_star`, with the
upper-left entry in place of the lower-right entry. -/
theorem generically_tetrahedron_of_first_star (hR : DominantSteps R)
    (hloc : Generically fun y : Fin 3 × Fin n → K ↦
      ∀ q', LocalEquation A (tripleOf y) q' ↔ q' = R (tripleOf y))
    (ha : ∀ p, A p 0 0 ≠ 0) (hc : ∀ p p', A p 1 0 = A p' 1 0 → p = p')
    (hdet : Generically fun p : Fin n → K ↦ (A p).det ≠ 0) :
    Generically fun x : Fin 6 × Fin n → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) :=
  ((generically_pathsDomain hR hloc).and (generically_rightPath hR hdet)).mono fun x hx ↦
    paths_eq_of_first_star A R (fun q ↦ ∀ q', LocalEquation A q q' ↔ q' = R q)
      (fun _ hq ↦ hq) ha hc (stateOf x) hx.1 hx.2

end IntegrableSystems.Simplex.TGL2BirCurveGeneric
