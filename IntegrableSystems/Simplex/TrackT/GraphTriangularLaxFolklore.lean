module

public import IntegrableSystems.Simplex.TrackT.LaxOutputSeparation
public import Mathlib.Tactic

/-!
# Graph-supported triangular Lax families

Both entries in the upper row may vary. The lower-right entry is a fixed nonzero scalar,
and equality of upper-right labels is assumed to imply equality of upper-left labels.
The original global local iff then implies the tetrahedron equation. Zero upper-left
labels force carrier collapse; otherwise actual six-product entries recover matrix labels.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TrackT.GraphTriangularLaxFolklore

open GroupTetrahedronMaps RefactorizationPrinciple

variable {K X : Type*} [Field K]

/-- The two varying upper-row labels, with a fixed lower-right entry. -/
def matrix (d s t : K) : Matrix (Fin 2) (Fin 2) K := !![s, t; 0, d]

/-- The literal increasing-output and decreasing-input local relation. -/
def LocalEquation (d : K) (a b : X → K) (q q' : Triple X) : Prop :=
  LaxEmbeddingBridge.LocalEquation (fun x ↦ matrix d (a x) (b x)) q q'

/-- The actual canonical six-factor product, before any scalar cancellation. -/
theorem canonical_product_formula (d : K) (a b : X → K) (s : State X) :
    canonicalProduct (LaxEmbeddingBridge.factor (fun x ↦ matrix d (a x) (b x))) s =
      !![a (s 0) * a (s 1) * a (s 3), b (s 0) * a (s 2) * a (s 4),
          (d * a (s 0) * b (s 1) + b (s 0) * b (s 2)) * a (s 5),
          (d * a (s 0) * b (s 1) + b (s 0) * b (s 2)) * b (s 5) +
            d * b (s 0) * a (s 2) * b (s 4) + d ^ 2 * a (s 0) * a (s 1) * b (s 3);
        0, d * a (s 2) * a (s 4), d * b (s 2) * a (s 5),
          d * b (s 2) * b (s 5) + d ^ 2 * a (s 2) * b (s 4);
        0, 0, d ^ 2 * a (s 5), d ^ 2 * b (s 5);
        0, 0, 0, d ^ 3] := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [canonicalProduct, word, LaxEmbeddingBridge.factor,
    LaxEmbeddingBridge.planeFactor, matrix, Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals ring

/-- On the nonzero diagonal chart, the graph condition makes the six actual product
entries sufficient to recover every matrix label. Carrier injectivity is not assumed. -/
theorem canonical_matrix_recovery (d : K) (a b : X → K) (hd : d ≠ 0)
    (ha : ∀ x, a x ≠ 0) (hg : ∀ x y, b x = b y → a x = a y)
    (s t : State X)
    (h : canonicalProduct (LaxEmbeddingBridge.factor (fun x ↦ matrix d (a x) (b x))) s =
      canonicalProduct (LaxEmbeddingBridge.factor (fun x ↦ matrix d (a x) (b x))) t) :
    ∀ i, matrix d (a (s i)) (b (s i)) = matrix d (a (t i)) (b (t i)) := by
  rw [canonical_product_formula, canonical_product_formula] at h
  have h5 : d ^ 2 * b (s 5) = d ^ 2 * b (t 5) := congrArg (fun M ↦ M 2 3) h
  have e5 := mul_left_cancel₀ (pow_ne_zero 2 hd) h5
  have f5 := hg _ _ e5
  have h2 : d * b (s 2) * a (s 5) = d * b (t 2) * a (t 5) :=
    congrArg (fun M ↦ M 1 2) h
  rw [f5] at h2
  have e2 := mul_left_cancel₀ hd (mul_right_cancel₀ (ha (t 5)) h2)
  have f2 := hg _ _ e2
  have h4 : d * b (s 2) * b (s 5) + d ^ 2 * a (s 2) * b (s 4) =
      d * b (t 2) * b (t 5) + d ^ 2 * a (t 2) * b (t 4) :=
    congrArg (fun M ↦ M 1 3) h
  rw [e2, e5, f2] at h4
  have e4 := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hd) (ha (t 2)))
    (add_left_cancel h4)
  have f4 := hg _ _ e4
  have h0 : b (s 0) * a (s 2) * a (s 4) = b (t 0) * a (t 2) * a (t 4) :=
    congrArg (fun M ↦ M 0 1) h
  rw [f2, f4] at h0
  have e0 := mul_right_cancel₀ (ha (t 2)) (mul_right_cancel₀ (ha (t 4)) h0)
  have f0 := hg _ _ e0
  have h1 : (d * a (s 0) * b (s 1) + b (s 0) * b (s 2)) * a (s 5) =
      (d * a (t 0) * b (t 1) + b (t 0) * b (t 2)) * a (t 5) :=
    congrArg (fun M ↦ M 0 2) h
  rw [f0, e0, e2, f5] at h1
  have e1 := mul_left_cancel₀ (mul_ne_zero hd (ha (t 0)))
    (add_right_cancel (mul_right_cancel₀ (ha (t 5)) h1))
  have f1 := hg _ _ e1
  have h3 : (d * a (s 0) * b (s 1) + b (s 0) * b (s 2)) * b (s 5) +
        d * b (s 0) * a (s 2) * b (s 4) + d ^ 2 * a (s 0) * a (s 1) * b (s 3) =
      (d * a (t 0) * b (t 1) + b (t 0) * b (t 2)) * b (t 5) +
        d * b (t 0) * a (t 2) * b (t 4) + d ^ 2 * a (t 0) * a (t 1) * b (t 3) :=
    congrArg (fun M ↦ M 0 3) h
  rw [f0, f1, f2, e0, e1, e2, e4, e5] at h3
  have e3 := mul_left_cancel₀
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hd) (ha (t 0))) (ha (t 1)))
    (add_left_cancel h3)
  have he (i : Fin 6) : b (s i) = b (t i) := by fin_cases i <;> assumption
  intro i
  rw [he i, hg _ _ (he i)]

/-- The five exact scalar constraints of the original local matrix equation. -/
theorem local_iff (d : K) (a b : X → K) (q q' : Triple X) :
    LocalEquation d a b q q' ↔
      a q'.1 * a q'.2.1 = a q.1 * a q.2.1 ∧
      b q'.1 * a q'.2.2 = b q.1 * a q.2.1 ∧
      b q'.1 * b q'.2.2 + d * a q'.1 * b q'.2.1 = b q.2.1 ∧
      d * a q'.2.2 = d * a q.2.2 ∧ d * b q'.2.2 = d * b q.2.2 := by
  simp [LocalEquation, LaxEmbeddingBridge.LocalEquation, matrix, emb12, emb13, emb23,
    mul_comm, mul_left_comm, and_assoc]

/-- With a nonzero fixed lower-right entry, a zero upper-left label forces carrier
collapse under the original local iff, before imposing the graph condition. -/
theorem subsingleton_of_zero (d : K) (a b : X → K) (R : Triple X → Triple X)
    (hd : d ≠ 0) (o : X) (ho : a o = 0)
    (h : ∀ q q', LocalEquation d a b q q' ↔ q' = R q) : Subsingleton X := by
  by_cases hb : b o = 0
  · constructor
    intro x y
    have hx : LocalEquation d a b (o, o, o) (o, x, o) := by
      rw [local_iff]
      simp [ho, hb]
    have hy : LocalEquation d a b (o, o, o) (o, y, o) := by
      rw [local_iff]
      simp [ho, hb]
    exact congrArg (fun q : Triple X ↦ q.2.1)
      (((h _ _).mp hx).trans ((h _ _).mp hy).symm)
  · have hz (x : X) : a x = 0 := by
      have he := (local_iff d a b (o, x, o) (R (o, x, o))).mp
        ((h _ _).mpr rfl)
      have hw : a (R (o, x, o)).2.2 = 0 :=
        (mul_left_cancel₀ hd he.2.2.2.1).trans ho
      have he' : 0 = b o * a x := by simpa [hw] using he.2.1
      exact (mul_eq_zero.mp he'.symm).resolve_left hb
    constructor
    intro x y
    let q : Triple X := (o, o, o)
    have he := (local_iff d a b q (R q)).mp ((h _ _).mpr rfl)
    have hx : LocalEquation d a b q ((R q).1, x, (R q).2.2) := by
      rw [local_iff]
      simpa only [hz, mul_zero, zero_mul, add_zero] using he
    have hy : LocalEquation d a b q ((R q).1, y, (R q).2.2) := by
      rw [local_iff]
      simpa only [hz, mul_zero, zero_mul, add_zero] using he
    exact congrArg (fun t : Triple X ↦ t.2.1)
      (((h q _).mp hx).trans ((h q _).mp hy).symm)

/-- The original literal Lax implication for graph-supported varying upper rows. The
graph premise is explicit, while nonzero upper-left labels and injective carrier labels
are not assumed. The lower-right entry is the one fixed nonzero parameter. -/
theorem graphSupported (d : K) (a b : X → K) (R : Triple X → Triple X) (hd : d ≠ 0)
    (hg : ∀ x y, b x = b y → a x = a y)
    (h : ∀ q q' : Triple X,
      emb12 (matrix d (a q'.1) (b q'.1)) * emb13 (matrix d (a q'.2.1) (b q'.2.1)) *
          emb23 (matrix d (a q'.2.2) (b q'.2.2)) =
        emb23 (matrix d (a q.2.2) (b q.2.2)) * emb13 (matrix d (a q.2.1) (b q.2.1)) *
          emb12 (matrix d (a q.1) (b q.1)) ↔ q' = R q) : IsTetrahedronMap R := by
  by_cases ha : ∀ x, a x ≠ 0
  · exact LaxOutputSeparation.tetrahedron_of_local_iff_of_matrix_recovery
      (fun x ↦ matrix d (a x) (b x)) R h (canonical_matrix_recovery d a b hd ha hg)
  · push Not at ha
    obtain ⟨o, ho⟩ := ha
    let := subsingleton_of_zero d a b R hd o ho h
    intro s
    exact Subsingleton.elim _ _

/-- Every function graph `a=f∘b` satisfies the stated graph premise, without any
injectivity, characteristic or regularity requirement on `f` or on the carrier labels. -/
theorem functionFamily (d : K) (f : K → K) (b : X → K) (R : Triple X → Triple X)
    (hd : d ≠ 0)
    (h : ∀ q q', LocalEquation d (f ∘ b) b q q' ↔ q' = R q) : IsTetrahedronMap R :=
  graphSupported d (f ∘ b) b R hd (fun _ _ he ↦ congrArg f he) h

end IntegrableSystems.Simplex.TrackT.GraphTriangularLaxFolklore
