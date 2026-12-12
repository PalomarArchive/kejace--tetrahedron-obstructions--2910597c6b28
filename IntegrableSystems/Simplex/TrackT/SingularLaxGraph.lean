module

public import IntegrableSystems.Simplex.TrackT.SingularLaxSupport
public import IntegrableSystems.Simplex.TrackT.ReciprocalLaxFolklore
public import IntegrableSystems.Simplex.TrackT.TriangularLaxFolklore
public import IntegrableSystems.Simplex.TrackT.LowerTriangularLaxFolklore

/-!
# Classification and the literal implication for singular graph families

The explicit graph premise says that equal lower labels have equal upper labels; it does
not require distinct carrier points to have distinct labels. On this family, global local
existence forces a common triangular orientation or a constant nonzero off-diagonal product.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.SingularLaxGraph

open GroupTetrahedronMaps RefactorizationPrinciple FixedDiagonalLaxStructure SingularLaxSupport

variable {K X : Type*} [Field K]

/-- On the nonzero-product branch, the explicit graph condition turns global existence into
constancy of the off-diagonal product. Only the actual last outputs are compared. -/
theorem products_eq_of_graph (d : K) (b c : X → K) (hd : d ≠ 0)
    (hg : ∀ x y, c x = c y → b x = b y)
    (hs : ∀ q : Triple X, ∃ q', LocalEquation 0 d b c q q')
    (hn : ∀ x, b x * c x ≠ 0) (x y : X) : b x * c x = b y * c y := by
  obtain ⟨e, he⟩ := upper_one_of_solvable d b c hd hs hn x
  obtain ⟨q', hq'⟩ := hs (e, x, y)
  obtain ⟨r', hr'⟩ := hs (e, y, x)
  obtain ⟨_, hq, hpq⟩ := local_constraints d b c hd (e, x, y) q' hq'
  obtain ⟨_, hr, hpr⟩ := local_constraints d b c hd (e, y, x) r' hr'
  have hc : c q'.2.2 = c r'.2.2 := by
    simp only [he, one_mul] at hq hr
    linear_combination hq - hr
  have hb := hg q'.2.2 r'.2.2 hc
  calc
    b x * c x = b r'.2.2 * c r'.2.2 := hpr.symm
    _ = b q'.2.2 * c q'.2.2 := by rw [hb, hc]
    _ = b y * c y := hpq

/-- Global existence classifies the stated graph-supported family: it has one common
triangular orientation or one constant nonzero off-diagonal product. The graph condition is
an explicit family hypothesis, and uniqueness and nonempty-carrier assumptions are absent. -/
theorem solvable_classification (d : K) (b c : X → K) (hd : d ≠ 0)
    (hg : ∀ x y, c x = c y → b x = b y)
    (hs : ∀ q : Triple X, ∃ q', LocalEquation 0 d b c q q') :
    (∀ x, b x = 0) ∨ (∀ x, c x = 0) ∨ ∃ κ : K, κ ≠ 0 ∧ ∀ x, b x * c x = κ := by
  rcases product_support_dichotomy d b c hd hs with hz | hn
  · rcases axis_dichotomy_of_zero_product d b c hd hs hz with hb | hc
    · exact Or.inl hb
    · exact Or.inr (Or.inl hc)
  · by_cases he : Nonempty X
    · obtain ⟨x⟩ := he
      exact Or.inr (Or.inr ⟨b x * c x, hn x,
        fun y ↦ products_eq_of_graph d b c hd hg hs hn y x⟩)
    · exact Or.inl (fun x ↦ (he ⟨x⟩).elim)

private theorem zeroFirst_of_graph (d : K) (b c : X → K) (R : Triple X → Triple X)
    (hd : d ≠ 0) (hg : ∀ x y, c x = c y → b x = b y)
    (h : ∀ q q', LocalEquation 0 d b c q q' ↔ q' = R q) : IsTetrahedronMap R := by
  have hs : ∀ q : Triple X, ∃ q', LocalEquation 0 d b c q q' :=
    fun q ↦ ⟨R q, (h q (R q)).mpr rfl⟩
  rcases solvable_classification d b c hd hg hs with hb | hc | ⟨κ, hκ, hp⟩
  · apply LowerTriangularLaxFolklore.fixedDiagonalLowerTriangular 0 d c R
    intro q q'
    simpa only [LocalEquation, LaxEmbeddingBridge.LocalEquation, matrix,
      LowerTriangularLaxFolklore.matrix, hb] using h q q'
  · apply TriangularLaxFolklore.fixedDiagonalTriangular 0 d b R
    intro q q'
    simpa only [LocalEquation, LaxEmbeddingBridge.LocalEquation, matrix,
      TriangularLaxFolklore.matrix, hc] using h q q'
  · exact ReciprocalLaxFolklore.zeroFirstDiagonal_constantProduct d κ b c R hd hκ hp h

/-- The literal original implication for both single-zero diagonal orientations under the
explicit graph premise. Constancy of the product is derived, not assumed, and duplicate
carrier labels are permitted. This theorem imposes no characteristic restriction. -/
theorem fixedDiagonal_singleZero_of_graph (a d : K) (b c : X → K)
    (R : Triple X → Triple X) (hdiag : (a = 0 ∧ d ≠ 0) ∨ (a ≠ 0 ∧ d = 0))
    (hg : ∀ x y, c x = c y → b x = b y)
    (h : ∀ q q' : Triple X,
      emb12 (matrix a d (b q'.1) (c q'.1)) * emb13 (matrix a d (b q'.2.1) (c q'.2.1)) *
          emb23 (matrix a d (b q'.2.2) (c q'.2.2)) =
        emb23 (matrix a d (b q.2.2) (c q.2.2)) * emb13 (matrix a d (b q.2.1) (c q.2.1)) *
          emb12 (matrix a d (b q.1) (c q.1)) ↔ q' = R q) : IsTetrahedronMap R := by
  rcases hdiag with ⟨rfl, hd⟩ | ⟨ha, rfl⟩
  · exact zeroFirst_of_graph d b c R hd hg h
  · have hl : ∀ q q', LocalEquation a 0 b c q q' ↔ q' = R q := h
    have hr : ∀ q q', LocalEquation 0 a b c q q' ↔
        q' = FirstCompanionEntwining.reflect R q := by
      intro q q'
      rw [ReciprocalLaxFolklore.local_reflection_iff, hl]
      constructor <;> intro he
      all_goals
        simpa only [FirstCompanionEntwining.reverseTriple, FirstCompanionEntwining.reflect,
          Function.comp_apply] using congrArg FirstCompanionEntwining.reverseTriple he
    have ht := zeroFirst_of_graph a b c (FirstCompanionEntwining.reflect R) ha hg hr
    simpa only [FirstCompanionEntwining.reflect_reflect] using
      FirstCompanionEntwining.reflect_tetrahedron (FirstCompanionEntwining.reflect R) ht

/-- A literal graph-family formulation: the upper entry is any function of the lower
entry, with no injectivity assumption on either that function or the carrier label. -/
theorem fixedDiagonal_singleZero_of_function (a d : K) (f : K → K) (c : X → K)
    (R : Triple X → Triple X) (hdiag : (a = 0 ∧ d ≠ 0) ∨ (a ≠ 0 ∧ d = 0))
    (h : ∀ q q' : Triple X,
      emb12 (matrix a d (f (c q'.1)) (c q'.1)) *
          emb13 (matrix a d (f (c q'.2.1)) (c q'.2.1)) *
          emb23 (matrix a d (f (c q'.2.2)) (c q'.2.2)) =
        emb23 (matrix a d (f (c q.2.2)) (c q.2.2)) *
          emb13 (matrix a d (f (c q.2.1)) (c q.2.1)) *
          emb12 (matrix a d (f (c q.1)) (c q.1)) ↔ q' = R q) : IsTetrahedronMap R :=
  fixedDiagonal_singleZero_of_graph a d (fun x ↦ f (c x)) c R hdiag
    (fun _ _ he ↦ congrArg f he) h

end IntegrableSystems.Simplex.TrackT.SingularLaxGraph
