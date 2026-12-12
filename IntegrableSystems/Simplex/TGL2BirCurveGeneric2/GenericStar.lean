module

public import IntegrableSystems.Simplex.TGL2BirCurveGeneric.Steps

/-!
# Generic star recovery with generically nonzero diagonal entries, and generic inverses

`TGL2BirCurveGeneric.LocalStar` assumes that a diagonal entry of the blocks never vanishes.
For a polynomial family such as `[[a(t), b(t)], [t, d(t)]]` with `d` a nonconstant polynomial
that assumption fails at the roots of `d`. The proofs only cancel the diagonal entry at
endpoint labels of the right path, so it is enough that it is nonzero there.

* `paths_eq_of_last_star_at`, `paths_eq_of_first_star_at`: star recovery at one state, with
  the diagonal entry nonzero only at the endpoint labels of the right path.
* `generically_tetrahedron_of_last_star'`, `generically_tetrahedron_of_first_star'`: the
  generic tetrahedron equation, with the diagonal entry only generically nonzero.

Generic inverses (`leftPath_rightPath`, `generically_tetrahedron_of_inverse`). If `S` undoes `R`
on the four inputs of the right path of `R` at `s`, then the left path of `S` undoes the right
path of `R` at `s`. Hence: if the step maps of `R` and of `S` are dominant, `S ∘ R` and
`R ∘ S` are the identity on generic triangles, and `S` satisfies the tetrahedron equation at a
generic state, so does `R`. The genericity hypotheses on triangles are stated on the coordinates
of a state (`TriGeneric`), so that no dominance of the triple maps themselves is needed.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2BirCurveGeneric2

open MvPolynomial Matrix
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TrackT.InvertibleLaxEmbedding
open IntegrableSystems.Simplex.TGL2BirCurve
open IntegrableSystems.Simplex.TGL2BirCurveGeneric
open IntegrableSystems.Simplex.TGL2Algebraic (Generically stateOf tripleOf pathsDomain_iff)

section AtState

variable {K X : Type*} [Field K]

variable (A : X → Matrix (Fin 2) (Fin 2) K) (R : Triple X → Triple X) (G : Triple X → Prop)
  (hG : ∀ q, G q → ∀ q', LocalEquation A q q' ↔ q' = R q)

include hG

/-- **Last-star recovery at one state**, with the lower-right entry nonzero only at the
endpoint labels of the right path. -/
theorem paths_eq_of_last_star_at (hc : ∀ x y, A x 1 0 = A y 1 0 → x = y) (s : State X)
    (hs : PathsDomain R G s) (hdet : ∀ m : Fin 6, (A (rightPath R s m)).det ≠ 0)
    (hd : ∀ m : Fin 6, A (rightPath R s m) 1 1 ≠ 0) :
    leftPath R s = rightPath R s := by
  have hloc : ∀ q, G q → LocalEquation A q (R q) := fun q hq ↦ (hG q hq (R q)).mpr rfl
  have hp := canonicalProduct_paths_of_local A R G hloc s hs
  have hf (j : Fin 4) := congrArg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M 3 j) hp
  simp only [forward_last_row] at hf
  have h3 : leftPath R s 3 = rightPath R s 3 := hc _ _ (hf 0)
  have h4 : leftPath R s 4 = rightPath R s 4 := by
    have e : A (leftPath R s 3) 1 1 * A (leftPath R s 4) 1 0 =
        A (rightPath R s 3) 1 1 * A (rightPath R s 4) 1 0 := hf 1
    rw [h3] at e
    exact hc _ _ (mul_left_cancel₀ (hd 3) e)
  have h5 : leftPath R s 5 = rightPath R s 5 := by
    have e : A (leftPath R s 3) 1 1 * A (leftPath R s 4) 1 1 * A (leftPath R s 5) 1 0 =
        A (rightPath R s 3) 1 1 * A (rightPath R s 4) 1 1 * A (rightPath R s 5) 1 0 := hf 2
    rw [h3, h4] at e
    exact hc _ _ (mul_left_cancel₀ (mul_ne_zero (hd 3) (hd 4)) e)
  have he := face_product_eq_of_last_star (factor A) _ _
    (congrArg (factor A 3) h3) (congrArg (factor A 4) h4) (congrArg (factor A 5) h5)
    (factor_isUnit_of_det A _ _ (hdet 3)) (factor_isUnit_of_det A _ _ (hdet 4))
    (factor_isUnit_of_det A _ _ (hdet 5)) hp
  let q := readTriple (step₁₂₄ R (step₁₃₄ R (step₂₃₄ R s))) 0 1 2
  have hGq : G q := (hs 3).2
  have hq : readTriple (rightPath R s) 0 1 2 = R q := by
    simp [q, rightPath, step₁₂₃, onTriple, readTriple]
  have hl : LocalUniqueness.LocalRelation (factor A) 0 1 2 q
      (readTriple (leftPath R s) 0 1 2) := by
    simpa only [LocalUniqueness.LocalRelation, LocalRefactorization, ← hq,
      readTriple, mul_assoc, ← he] using (refactorizes_of_local A R G hloc).face123 q hGq
  have ht := ((hG q hGq _).mp ((localRelation_iff A 0 q _).mp hl)).trans hq.symm
  funext i
  fin_cases i
  · simpa [readTriple] using congrArg (fun q : Triple X ↦ q.1) ht
  · exact congrArg (fun q : Triple X ↦ q.2.1) ht
  · exact congrArg (fun q : Triple X ↦ q.2.2) ht
  · exact h3
  · exact h4
  · exact h5

/-- **First-star recovery at one state**, with the upper-left entry nonzero only at the
endpoint labels of the right path. -/
theorem paths_eq_of_first_star_at (hc : ∀ x y, A x 1 0 = A y 1 0 → x = y) (s : State X)
    (hs : PathsDomain R G s) (hdet : ∀ m : Fin 6, (A (rightPath R s m)).det ≠ 0)
    (ha : ∀ m : Fin 6, A (rightPath R s m) 0 0 ≠ 0) :
    leftPath R s = rightPath R s := by
  have hloc : ∀ q, G q → LocalEquation A q (R q) := fun q hq ↦ (hG q hq (R q)).mpr rfl
  have hp := canonicalProduct_paths_of_local A R G hloc s hs
  have hf (i : Fin 4) := congrArg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M i 0) hp
  simp only [forward_first_column] at hf
  have h3 : leftPath R s 3 = rightPath R s 3 := hc _ _ (hf 3)
  have h1 : leftPath R s 1 = rightPath R s 1 := by
    have e : A (leftPath R s 1) 1 0 * A (leftPath R s 3) 0 0 =
        A (rightPath R s 1) 1 0 * A (rightPath R s 3) 0 0 := hf 2
    rw [h3] at e
    exact hc _ _ (mul_right_cancel₀ (ha 3) e)
  have h0 : leftPath R s 0 = rightPath R s 0 := by
    have e : A (leftPath R s 0) 1 0 * A (leftPath R s 1) 0 0 * A (leftPath R s 3) 0 0 =
        A (rightPath R s 0) 1 0 * A (rightPath R s 1) 0 0 * A (rightPath R s 3) 0 0 := hf 1
    rw [h1, h3] at e
    exact hc _ _ (mul_right_cancel₀ (ha 1) (mul_right_cancel₀ (ha 3) e))
  have he := face_product_eq_of_star (factor A) (disjointCommute A) _ _
    (congrArg (factor A 0) h0) (congrArg (factor A 1) h1) (congrArg (factor A 3) h3)
    (factor_isUnit_of_det A _ _ (hdet 0)) (factor_isUnit_of_det A _ _ (hdet 1))
    (factor_isUnit_of_det A _ _ (hdet 3)) hp
  let q := readTriple (step₁₃₄ R (step₁₂₄ R (step₁₂₃ R s))) 2 4 5
  have hGq : G q := (hs 3).1
  have hq : readTriple (leftPath R s) 2 4 5 = R q := by
    simp [q, leftPath, step₂₃₄, onTriple, readTriple]
  have hl : LocalUniqueness.LocalRelation (factor A) 2 4 5 q
      (readTriple (rightPath R s) 2 4 5) := by
    simpa only [LocalUniqueness.LocalRelation, LocalRefactorization, ← hq,
      readTriple, mul_assoc, he] using (refactorizes_of_local A R G hloc).face234 q hGq
  have ht := ((hG q hGq _).mp ((localRelation_iff A 3 q _).mp hl)).trans hq.symm
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact (congrArg (fun q : Triple X ↦ q.1) ht).symm
  · exact h3
  · exact (congrArg (fun q : Triple X ↦ q.2.1) ht).symm
  · exact (congrArg (fun q : Triple X ↦ q.2.2) ht).symm

end AtState

section Generic

variable {K : Type*} [Field K] {n : ℕ} {R : Triple (Fin n → K) → Triple (Fin n → K)}
  (A : (Fin n → K) → Matrix (Fin 2) (Fin 2) K)

/-- **Generic last-star recovery**, with the lower-right entry only generically nonzero. -/
theorem generically_tetrahedron_of_last_star' (hR : DominantSteps R)
    (hloc : Generically fun y : Fin 3 × Fin n → K ↦
      ∀ q', LocalEquation A (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hd : Generically fun p : Fin n → K ↦ A p 1 1 ≠ 0)
    (hc : ∀ p p', A p 1 0 = A p' 1 0 → p = p')
    (hdet : Generically fun p : Fin n → K ↦ (A p).det ≠ 0) :
    Generically fun x : Fin 6 × Fin n → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) :=
  ((generically_pathsDomain hR hloc).and (generically_rightPath hR (hdet.and hd))).mono
    fun x hx ↦ paths_eq_of_last_star_at A R (fun q ↦ ∀ q', LocalEquation A q q' ↔ q' = R q)
      (fun _ hq ↦ hq) hc (stateOf x) hx.1 (fun m ↦ (hx.2 m).1) (fun m ↦ (hx.2 m).2)

/-- **Generic first-star recovery**, with the upper-left entry only generically nonzero. -/
theorem generically_tetrahedron_of_first_star' (hR : DominantSteps R)
    (hloc : Generically fun y : Fin 3 × Fin n → K ↦
      ∀ q', LocalEquation A (tripleOf y) q' ↔ q' = R (tripleOf y))
    (ha : Generically fun p : Fin n → K ↦ A p 0 0 ≠ 0)
    (hc : ∀ p p', A p 1 0 = A p' 1 0 → p = p')
    (hdet : Generically fun p : Fin n → K ↦ (A p).det ≠ 0) :
    Generically fun x : Fin 6 × Fin n → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) :=
  ((generically_pathsDomain hR hloc).and (generically_rightPath hR (hdet.and ha))).mono
    fun x hx ↦ paths_eq_of_first_star_at A R (fun q ↦ ∀ q', LocalEquation A q q' ↔ q' = R q)
      (fun _ hq ↦ hq) hc (stateOf x) hx.1 (fun m ↦ (hx.2 m).1) (fun m ↦ (hx.2 m).2)

end Generic

section Inverse

variable {X : Type*}

/-- If `S` undoes `R` on the four inputs of the right path of `R` at `s`, the left path of `S`
undoes the right path of `R`. -/
theorem leftPath_rightPath (R S : Triple X → Triple X) (s : State X)
    (h : ∀ m, S (R (rightInputs R s m)) = rightInputs R s m) :
    leftPath S (rightPath R s) = s := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [rightInputs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 h3
  have k3 : step₁₂₃ S (step₁₂₃ R (step₁₂₄ R (step₁₃₄ R (step₂₃₄ R s)))) =
      step₁₂₄ R (step₁₃₄ R (step₂₃₄ R s)) :=
    onTriple_onTriple S R 0 1 2 _ (by decide) (by decide) (by decide) h3
  have k2 : step₁₂₄ S (step₁₂₄ R (step₁₃₄ R (step₂₃₄ R s))) = step₁₃₄ R (step₂₃₄ R s) :=
    onTriple_onTriple S R 0 3 4 _ (by decide) (by decide) (by decide) h2
  have k1 : step₁₃₄ S (step₁₃₄ R (step₂₃₄ R s)) = step₂₃₄ R s :=
    onTriple_onTriple S R 1 3 5 _ (by decide) (by decide) (by decide) h1
  have k0 : step₂₃₄ S (step₂₃₄ R s) = s :=
    onTriple_onTriple S R 2 4 5 _ (by decide) (by decide) (by decide) h0
  simp only [leftPath, rightPath]
  rw [k3, k2, k1, k0]

variable {K : Type*} [Field K] {n : ℕ}

/-- A property of the triangle `(i, j, k)` of a state holds at a generic state. -/
def TriGeneric (P : Triple (Fin n → K) → Prop) (i j k : Fin 6) : Prop :=
  Generically fun x : Fin 6 × Fin n → K ↦ P (readTriple (stateOf x) i j k)

theorem TriGeneric.comp {P : Triple (Fin n → K) → Prop} {i j k : Fin 6}
    (h : TriGeneric P i j k) {Φ : (Fin 6 × Fin n → K) → (Fin 6 × Fin n → K)}
    (hΦ : Dominant Φ) : Generically fun x ↦ P (readTriple (stateOf (Φ x)) i j k) :=
  generically_comp hΦ h

/-- A generic property of triples is generic on every triangle. -/
theorem triGeneric_of {P : Triple (Fin n → K) → Prop}
    (h : Generically fun y : Fin 3 × Fin n → K ↦ P (tripleOf y)) {i j k : Fin 6}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : TriGeneric P i j k :=
  generically_comp_injective _ (triEmb_injective hij hik hjk) h

/-- The four triangles of the right path. -/
structure RightTriGeneric (P : Triple (Fin n → K) → Prop) : Prop where
  t245 : TriGeneric P 2 4 5
  t135 : TriGeneric P 1 3 5
  t034 : TriGeneric P 0 3 4
  t012 : TriGeneric P 0 1 2

variable {R : Triple (Fin n → K) → Triple (Fin n → K)}

/-- The four inputs of the right path stay in a set that is generic on the four triangles. -/
theorem generically_rightInputs (hR : DominantSteps R) {P : Triple (Fin n → K) → Prop}
    (hP : RightTriGeneric P) :
    Generically fun x ↦ ∀ m, P (rightInputs R (stateOf x) m) := by
  have r1 := hP.t245.comp Dominant.id
  have r2 := hP.t135.comp hR.s234
  have r3 := hP.t034.comp (hR.s234.comp hR.s134)
  have r4 := hP.t012.comp ((hR.s234.comp hR.s134).comp hR.s124)
  refine (r1.and (r2.and (r3.and r4))).mono fun x hx m ↦ ?_
  fin_cases m
  exacts [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]

/-- **Generic tetrahedron equation through a generic inverse.** -/
theorem generically_tetrahedron_of_inverse {S : Triple (Fin n → K) → Triple (Fin n → K)}
    (hR : DominantSteps R) (hS : DominantSteps S)
    (hSR : RightTriGeneric fun q ↦ S (R q) = q) (hRS : RightTriGeneric fun q ↦ R (S q) = q)
    (hT : Generically fun x : Fin 6 × Fin n → K ↦
      leftPath S (stateOf x) = rightPath S (stateOf x)) :
    Generically fun x : Fin 6 × Fin n → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) := by
  have hΦ := ((hR.s234.comp hR.s134).comp hR.s124).comp hR.s123
  have h2 := generically_comp hΦ ((generically_rightInputs hS hRS).and hT)
  refine ((generically_rightInputs hR hSR).and h2).mono fun x hx ↦ ?_
  have e1 : leftPath S (rightPath R (stateOf x)) = stateOf x :=
    leftPath_rightPath R S _ hx.1
  have e2 : leftPath S (rightPath R (stateOf x)) = rightPath S (rightPath R (stateOf x)) :=
    hx.2.2
  have e3 : leftPath R (rightPath S (rightPath R (stateOf x))) = rightPath R (stateOf x) :=
    leftPath_rightPath S R _ hx.2.1
  rw [← e2, e1] at e3
  exact e3

end Inverse

end IntegrableSystems.Simplex.TGL2BirCurveGeneric2
