module

public import IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
public import Mathlib.Tactic

/-!
# The literal Lax folklore claim for fixed-diagonal triangular families

The family is `[[a,b(x)],[0,d]]` on an arbitrary carrier. Singular diagonal products force
the carrier to be subsingleton under the original global local-uniqueness hypothesis.
On the nonsingular stratum that same hypothesis forces the labels to be injective.
Six-factor uniqueness is then proved from actual matrix entries for this family.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TrackT.TriangularLaxFolklore

open GroupTetrahedronMaps RefactorizationPrinciple

variable {K X : Type*} [Field K]

/-- A fixed-diagonal upper-triangular matrix with its scalar off-diagonal label. -/
def matrix (a d t : K) : Matrix (Fin 2) (Fin 2) K := !![a, t; 0, d]

/-- The original Lax relation, with increasing output and decreasing input products. -/
def LocalEquation (a d : K) (b : X → K) (q q' : Triple X) : Prop :=
  emb12 (matrix a d (b q'.1)) * emb13 (matrix a d (b q'.2.1)) *
      emb23 (matrix a d (b q'.2.2)) =
    emb23 (matrix a d (b q.2.2)) * emb13 (matrix a d (b q.2.1)) *
      emb12 (matrix a d (b q.1))

private theorem forward_product (a d x y z : K) :
    emb12 (matrix a d x) * emb13 (matrix a d y) * emb23 (matrix a d z) =
      !![a ^ 2, a * x, a * d * y + x * z; 0, a * d, d * z; 0, 0, d ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

private theorem reverse_product (a d x y z : K) :
    emb23 (matrix a d z) * emb13 (matrix a d y) * emb12 (matrix a d x) =
      !![a ^ 2, a * x, y; 0, a * d, d * z; 0, 0, d ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- The three exact scalar equations of the literal local matrix relation. -/
theorem local_iff (a d : K) (b : X → K) (q q' : Triple X) :
    LocalEquation a d b q q' ↔
      a * b q'.1 = a * b q.1 ∧
        a * d * b q'.2.1 + b q'.1 * b q'.2.2 = b q.2.1 ∧
          d * b q'.2.2 = d * b q.2.2 := by
  rw [LocalEquation, forward_product, reverse_product]
  constructor
  · intro h
    exact ⟨congrArg (fun M ↦ M 0 1) h, congrArg (fun M ↦ M 0 2) h,
      congrArg (fun M ↦ M 1 2) h⟩
  · rintro ⟨h1, h2, h3⟩
    ext i j
    fin_cases i <;> fin_cases j <;> first | exact h1 | exact h2 | exact h3 | rfl

/-- If the diagonal product vanishes, the local output is independent of its middle label.
Thus the original global uniqueness hypothesis forces the carrier to be subsingleton. -/
theorem subsingleton_of_singular (a d : K) (b : X → K) (R : Triple X → Triple X)
    (had : a * d = 0)
    (h : ∀ q q', LocalEquation a d b q q' ↔ q' = R q) : Subsingleton X := by
  constructor
  intro x y
  let q : Triple X := (x, x, x)
  have he := (local_iff a d b q (R q)).mp ((h q (R q)).mpr rfl)
  have hx : LocalEquation a d b q ((R q).1, x, (R q).2.2) := by
    rw [local_iff]
    simpa only [had, zero_mul, zero_add] using he
  have hy : LocalEquation a d b q ((R q).1, y, (R q).2.2) := by
    rw [local_iff]
    simpa only [had, zero_mul, zero_add] using he
  exact congrArg (fun t : Triple X ↦ t.2.1)
    (((h q _).mp hx).trans ((h q _).mp hy).symm)

/-- On a nonzero first diagonal, local uniqueness forces the original labels to be
injective. Injectivity is derived, not appended to the folklore hypothesis. -/
theorem label_injective (a d : K) (b : X → K) (R : Triple X → Triple X) (ha : a ≠ 0)
    (h : ∀ q q', LocalEquation a d b q q' ↔ q' = R q) : Function.Injective b := by
  intro x y hxy
  let q : Triple X := (x, x, x)
  have he := (local_iff a d b q (R q)).mp ((h q (R q)).mpr rfl)
  have hu : b (R q).1 = b x := mul_left_cancel₀ ha he.1
  have hx : LocalEquation a d b q (x, (R q).2.1, (R q).2.2) := by
    rw [local_iff]
    simpa only [hu] using he
  have hy : LocalEquation a d b q (y, (R q).2.1, (R q).2.2) := by
    rw [local_iff]
    simpa only [hu, ← hxy] using he
  exact congrArg (fun t : Triple X ↦ t.1)
    (((h q _).mp hx).trans ((h q _).mp hy).symm)

/-- The scalar local map in the original folklore orientation. -/
def map (a d : K) (q : Triple K) : Triple K :=
  (q.1, (q.2.1 - q.1 * q.2.2) / (a * d), q.2.2)

/-- The explicit rational map is the unique output of the literal local relation on the
entire scalar carrier whenever the fixed diagonal product is nonzero. -/
theorem local_map_iff (a d : K) (had : a * d ≠ 0) (q q' : Triple K) :
    LocalEquation a d id q q' ↔ q' = map a d q := by
  rw [local_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hx : q'.1 = q.1 := mul_left_cancel₀ (left_ne_zero_of_mul had) h1
    have hz : q'.2.2 = q.2.2 := mul_left_cancel₀ (right_ne_zero_of_mul had) h3
    refine Prod.ext hx (Prod.ext ?_ hz)
    change q'.2.1 = (q.2.1 - q.1 * q.2.2) / (a * d)
    apply (eq_div_iff had).mpr
    simp only [id_eq, hx, hz] at h2
    linear_combination h2
  · rintro rfl
    refine ⟨rfl, ?_, rfl⟩
    dsimp [map]
    field_simp [left_ne_zero_of_mul had, right_ne_zero_of_mul had]
    ring

/-- The regular scalar control has a nonfixed input over every field. -/
theorem map_nonfixed (a d : K) (had : a * d ≠ 0) :
    map a d (1, 0, 1) ≠ (1, 0, 1) := by
  intro h
  have hm := congrArg (fun q : Triple K ↦ q.2.1) h
  simp [map, had] at hm

/-- The actual six-factor product has a triangular recovery order. Every coefficient and
every mixed term comes from the original ordered matrix product. -/
theorem canonical_product_formula (a d : K) (b : X → K) (s : State X) :
    canonicalProduct (LaxEmbeddingBridge.factor (fun x ↦ matrix a d (b x))) s =
      !![a ^ 3, a ^ 2 * b (s 0), a * b (s 0) * b (s 2) + a ^ 2 * d * b (s 1),
          (b (s 0) * b (s 2) + a * d * b (s 1)) * b (s 5) +
            a * d * b (s 0) * b (s 4) + a ^ 2 * d ^ 2 * b (s 3);
        0, a ^ 2 * d, a * d * b (s 2), d * b (s 2) * b (s 5) + a * d ^ 2 * b (s 4);
        0, 0, a * d ^ 2, d ^ 2 * b (s 5);
        0, 0, 0, d ^ 3] := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [canonicalProduct, word, LaxEmbeddingBridge.factor,
    LaxEmbeddingBridge.planeFactor, matrix, Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals ring

/-- Actual six-factor uniqueness for this triangular family. The proof reads adjacent
entries first and then successively recovers the three remaining labels. -/
theorem canonical_injective (a d : K) (b : X → K) (ha : a ≠ 0) (hd : d ≠ 0)
    (hb : Function.Injective b) :
    Function.Injective (canonicalProduct
      (LaxEmbeddingBridge.factor (fun x ↦ matrix a d (b x)))) := by
  intro s t h
  rw [canonical_product_formula, canonical_product_formula] at h
  have h0 : a ^ 2 * b (s 0) = a ^ 2 * b (t 0) := congrArg (fun M ↦ M 0 1) h
  have h2 : a * d * b (s 2) = a * d * b (t 2) := congrArg (fun M ↦ M 1 2) h
  have h5 : d ^ 2 * b (s 5) = d ^ 2 * b (t 5) := congrArg (fun M ↦ M 2 3) h
  have e0 := mul_left_cancel₀ (pow_ne_zero 2 ha) h0
  have e2 := mul_left_cancel₀ (mul_ne_zero ha hd) h2
  have e5 := mul_left_cancel₀ (pow_ne_zero 2 hd) h5
  have h1 : a * b (s 0) * b (s 2) + a ^ 2 * d * b (s 1) =
      a * b (t 0) * b (t 2) + a ^ 2 * d * b (t 1) := congrArg (fun M ↦ M 0 2) h
  rw [e0, e2] at h1
  have e1 := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ha) hd) (add_left_cancel h1)
  have h4 : d * b (s 2) * b (s 5) + a * d ^ 2 * b (s 4) =
      d * b (t 2) * b (t 5) + a * d ^ 2 * b (t 4) := congrArg (fun M ↦ M 1 3) h
  rw [e2, e5] at h4
  have e4 := mul_left_cancel₀ (mul_ne_zero ha (pow_ne_zero 2 hd)) (add_left_cancel h4)
  have h3 : (b (s 0) * b (s 2) + a * d * b (s 1)) * b (s 5) +
        a * d * b (s 0) * b (s 4) + a ^ 2 * d ^ 2 * b (s 3) =
      (b (t 0) * b (t 2) + a * d * b (t 1)) * b (t 5) +
        a * d * b (t 0) * b (t 4) + a ^ 2 * d ^ 2 * b (t 3) :=
    congrArg (fun M ↦ M 0 3) h
  rw [e0, e1, e2, e4, e5] at h3
  have e3 := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hd))
    (add_left_cancel h3)
  funext i
  apply hb
  fin_cases i <;> assumption

/-- The full literal Lax folklore implication for every fixed-diagonal upper-triangular
family, on any carrier. Only the original global local iff is assumed. Singular diagonal
entries and duplicate labels are handled by that hypothesis itself. This is a family-specific
result; it makes no universal field-Lax or arbitrary-group assertion. -/
theorem fixedDiagonalTriangular (a d : K) (b : X → K) (R : Triple X → Triple X)
    (h : ∀ q q' : Triple X,
      emb12 (matrix a d (b q'.1)) * emb13 (matrix a d (b q'.2.1)) *
          emb23 (matrix a d (b q'.2.2)) =
        emb23 (matrix a d (b q.2.2)) * emb13 (matrix a d (b q.2.1)) *
          emb12 (matrix a d (b q.1)) ↔ q' = R q) : IsTetrahedronMap R := by
  by_cases had : a * d = 0
  · let := subsingleton_of_singular a d b R had h
    intro s
    exact Subsingleton.elim _ _
  · exact LaxEmbeddingBridge.tetrahedron_of_local_iff_of_injective
      (fun x ↦ matrix a d (b x)) R h
      (canonical_injective a d b (left_ne_zero_of_mul had) (right_ne_zero_of_mul had)
        (label_injective a d b R (left_ne_zero_of_mul had) h))

/-- The explicit scalar map is a total nontrivial tetrahedron map on the regular diagonal
stratum, in precisely the original folklore orientation. -/
theorem isTetrahedronMap_map (a d : K) (had : a * d ≠ 0) : IsTetrahedronMap (map a d) :=
  fixedDiagonalTriangular a d id (map a d) (local_map_iff a d had)

end IntegrableSystems.Simplex.TrackT.TriangularLaxFolklore
