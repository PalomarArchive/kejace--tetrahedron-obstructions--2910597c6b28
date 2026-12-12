module

public import IntegrableSystems.Simplex.TrackT.LowerTriangularLaxFolklore
public import Mathlib.Tactic

/-!
# A singular rank-one monomial Lax family

The matrices `[[t(x)^2,t(x)],[0,0]]` satisfy the original Lax implication over every
field and arbitrary carrier, without a nonzero or injective label premise. Required
closure and separation facts are derived from the original global local iff.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TrackT.RankOneMonomialLaxFolklore

open GroupTetrahedronMaps RefactorizationPrinciple LowerTriangularLaxFolklore

/-- The monomial map on any commutative group; its third input is unused. -/
def groupMap {G : Type*} [CommGroup G] (q : Triple G) : Triple G :=
  (q.1⁻¹, q.1 ^ 2 * q.2.1, q.1 * q.2.1)

/-- The actual four-step tetrahedron identity for the monomial group map. -/
theorem isTetrahedronMap_groupMap {G : Type*} [CommGroup G] :
    IsTetrahedronMap (groupMap (G := G)) := by
  intro s
  funext i
  fin_cases i <;>
    simp [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
      Function.update, groupMap]
  all_goals apply Additive.ofMul.injective
  all_goals simp only [ofMul_mul, ofMul_inv, ofMul_pow]
  all_goals abel

variable {K X : Type*} [Field K]

/-- The singular monomial matrix label, with two varying entries in its first row. -/
def matrix (t : K) : Matrix (Fin 2) (Fin 2) K := !![t ^ 2, t; 0, 0]

/-- Every matrix of this family is singular, including the zero-label boundary. -/
theorem matrix_det (t : K) : (matrix t).det = 0 := by simp [matrix, Matrix.det_fin_two]

/-- The original increasing-output and decreasing-input local equation. -/
def LocalEquation (t : X → K) (q q' : Triple X) : Prop :=
  LaxEmbeddingBridge.LocalEquation (fun x ↦ matrix (t x)) q q'

/-- The three literal scalar equations. The third input is absent from the product. -/
theorem local_iff (t : X → K) (q q' : Triple X) :
    LocalEquation t q q' ↔
      t q'.1 ^ 2 * t q'.2.1 ^ 2 = t q.1 ^ 2 * t q.2.1 ^ 2 ∧
      t q'.1 * t q'.2.2 ^ 2 = t q.1 * t q.2.1 ^ 2 ∧
      t q'.1 * t q'.2.2 = t q.2.1 := by
  simp [LocalEquation, LaxEmbeddingBridge.LocalEquation, matrix, emb12, emb13, emb23,
    mul_comm, and_assoc]
  intro _ _ _
  ext i
  fin_cases i <;> rfl

/-- A zero label makes every middle output possible on a zero input. Original
uniqueness therefore forces carrier collapse before any nonzero-label argument. -/
theorem subsingleton_of_zero (t : X → K) (R : Triple X → Triple X) (o : X) (ho : t o = 0)
    (h : ∀ q q', LocalEquation t q q' ↔ q' = R q) : Subsingleton X := by
  constructor
  intro x y
  have hx : LocalEquation t (o, o, o) (o, x, o) := by simp [local_iff, ho]
  have hy : LocalEquation t (o, o, o) (o, y, o) := by simp [local_iff, ho]
  exact congrArg (fun q : Triple X ↦ q.2.1)
    (((h _ _).mp hx).trans ((h _ _).mp hy).symm)

/-- Actual local solutions force the outer labels to be the inverse and product.
Only the two stated input labels are required to be nonzero. -/
theorem outer_labels (t : X → K) (q q' : Triple X)
    (hx : t q.1 ≠ 0) (hy : t q.2.1 ≠ 0) (h : LocalEquation t q q') :
    t q'.1 = (t q.1)⁻¹ ∧ t q'.2.2 = t q.1 * t q.2.1 := by
  obtain ⟨_, h2, h3⟩ := (local_iff t q q').mp h
  have hw : t q'.2.2 = t q.1 * t q.2.1 := by
    apply mul_left_cancel₀ hy
    linear_combination h2 - t q'.2.2 * h3
  refine ⟨?_, hw⟩
  apply mul_right_cancel₀ hx
  rw [inv_mul_cancel₀ hx]
  apply mul_right_cancel₀ hy
  simpa only [mul_assoc, ← hw, one_mul] using h3

/-- On the nonzero-label stratum, actual outputs generate products and inverses.
These are consequences of existence, not assumptions on the label image. -/
theorem image_closure (t : X → K) (R : Triple X → Triple X) (ht : ∀ x, t x ≠ 0)
    (h : ∀ q, LocalEquation t q (R q)) :
    (∀ x y, ∃ z, t z = t x * t y) ∧ (∀ x, ∃ y, t y = (t x)⁻¹) := by
  constructor
  · intro x y
    exact ⟨(R (x, y, x)).2.2, (outer_labels t _ _ (ht x) (ht y) (h _)).2⟩
  · intro x
    exact ⟨(R (x, x, x)).1, (outer_labels t _ _ (ht x) (ht x) (h _)).1⟩

/-- Original uniqueness separates even equal square labels on the nonzero stratum.
The unit-labelled point used in the proof is generated from actual outputs. -/
theorem square_label_injective (t : X → K) (R : Triple X → Triple X)
    (ht : ∀ x, t x ≠ 0) (h : ∀ q q', LocalEquation t q q' ↔ q' = R q) :
    Function.Injective (fun x ↦ t x ^ 2) := by
  intro x y hxy
  have hc := image_closure t R ht (fun q ↦ (h q (R q)).mpr rfl)
  obtain ⟨z, hz⟩ := hc.2 x
  obtain ⟨e, he⟩ := hc.1 x z
  have he1 : t e = 1 := by rw [he, hz, mul_inv_cancel₀ (ht x)]
  have hx : LocalEquation t (e, x, e) (e, x, x) := by simp [local_iff, he1]
  have hy : LocalEquation t (e, x, e) (e, y, x) := by simp [local_iff, he1, hxy]
  exact congrArg (fun q : Triple X ↦ q.2.1)
    (((h _ _).mp hx).trans ((h _ _).mp hy).symm)

/-- All three actual output labels are forced to be the displayed monomials.
The middle label is constructed using actual product closure, without choosing a square root. -/
theorem output_labels (t : X → K) (R : Triple X → Triple X) (ht : ∀ x, t x ≠ 0)
    (h : ∀ q q', LocalEquation t q q' ↔ q' = R q) (q : Triple X) :
    labelTriple t (R q) = ((t q.1)⁻¹, t q.1 ^ 2 * t q.2.1, t q.1 * t q.2.1) := by
  obtain ⟨hu, hw⟩ := outer_labels t q (R q) (ht q.1) (ht q.2.1) ((h _ _).mpr rfl)
  have hc := (image_closure t R ht (fun q ↦ (h q (R q)).mpr rfl)).1
  obtain ⟨p, hp⟩ := hc q.1 q.1
  obtain ⟨v, hv⟩ := hc p q.2.1
  have hv' : t v = t q.1 ^ 2 * t q.2.1 := by rw [hv, hp, pow_two]
  have hsol : LocalEquation t q ((R q).1, v, (R q).2.2) := by
    rw [local_iff]
    simp only [hu, hw, hv']
    constructor
    · field_simp [ht q.1]
    constructor
    · field_simp [ht q.1]
    · field_simp [ht q.1]
  have hm : v = (R q).2.1 := congrArg (fun q : Triple X ↦ q.2.1) ((h _ _).mp hsol)
  exact Prod.ext hu (Prod.ext ((congrArg t hm).symm.trans hv') hw)

/-- The original literal Lax implication for the full rank-one monomial family, over
every field and arbitrary carrier. Nonzero labels, image closure and injectivity are
derived from the original iff or replaced by its zero-label collapse consequence. -/
theorem rankOneMonomial (t : X → K) (R : Triple X → Triple X)
    (h : ∀ q q' : Triple X,
      emb12 (matrix (t q'.1)) * emb13 (matrix (t q'.2.1)) * emb23 (matrix (t q'.2.2)) =
        emb23 (matrix (t q.2.2)) * emb13 (matrix (t q.2.1)) * emb12 (matrix (t q.1)) ↔
          q' = R q) : IsTetrahedronMap R := by
  by_cases ht : ∀ x, t x ≠ 0
  · let c : X → Kˣ := fun x ↦ Units.mk0 (t x) (ht x)
    apply tetrahedron_of_injective_label c R groupMap
    · intro x y he
      apply square_label_injective t R ht h
      exact congrArg (fun u : Kˣ ↦ (u : K) ^ 2) he
    · intro q
      have he := output_labels t R ht h q
      apply Prod.ext
      · apply Units.ext
        exact congrArg (fun q : Triple K ↦ q.1) he
      · apply Prod.ext
        · apply Units.ext
          exact congrArg (fun q : Triple K ↦ q.2.1) he
        · apply Units.ext
          exact congrArg (fun q : Triple K ↦ q.2.2) he
    · exact isTetrahedronMap_groupMap
  · push Not at ht
    obtain ⟨o, ho⟩ := ht
    let := subsingleton_of_zero t R o ho h
    intro s
    exact Subsingleton.elim _ _

end IntegrableSystems.Simplex.TrackT.RankOneMonomialLaxFolklore
