module

public import IntegrableSystems.Simplex.TrackT.FixedDiagonalLaxStructure
public import IntegrableSystems.Simplex.TrackT.TriangularLaxFolklore
public import IntegrableSystems.Simplex.TrackT.LowerTriangularLaxFolklore

/-!
# The literal Lax implication for regular fixed-diagonal two-label families

Global local solvability forces one common triangular orientation when the fixed diagonal
product is nonzero, in every field characteristic. The original global local uniqueness
hypothesis therefore gives a tetrahedron map through the two verified triangular endpoints.
No off-diagonal injectivity or curve hypothesis is assumed.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.FixedDiagonalLaxFolklore

open GroupTetrahedronMaps RefactorizationPrinciple FixedDiagonalLaxStructure

variable {K X : Type*} [Field K]

/-- The original literal Lax folklore implication for the full fixed-diagonal two-label
family on its nonzero diagonal-product stratum. Either common triangular orientation is
derived from existence alone; the original uniqueness hypothesis then supplies the identity. -/
theorem fixedDiagonal_of_diagonal_product_ne_zero (a d : K) (b c : X → K)
    (R : Triple X → Triple X) (had : a * d ≠ 0)
    (h : ∀ q q' : Triple X,
      emb12 (matrix a d (b q'.1) (c q'.1)) * emb13 (matrix a d (b q'.2.1) (c q'.2.1)) *
          emb23 (matrix a d (b q'.2.2) (c q'.2.2)) =
        emb23 (matrix a d (b q.2.2) (c q.2.2)) * emb13 (matrix a d (b q.2.1) (c q.2.1)) *
          emb12 (matrix a d (b q.1) (c q.1)) ↔ q' = R q) : IsTetrahedronMap R := by
  have hs : ∀ q : Triple X, ∃ q', LocalEquation a d b c q q' :=
    fun q ↦ ⟨R q, (h q (R q)).mpr rfl⟩
  rcases axis_dichotomy_of_solvable a d b c had hs with hb | hc
  · apply LowerTriangularLaxFolklore.fixedDiagonalLowerTriangular a d c R
    intro q q'
    simpa only [matrix, LowerTriangularLaxFolklore.matrix, hb] using h q q'
  · apply TriangularLaxFolklore.fixedDiagonalTriangular a d b R
    intro q q'
    simpa only [matrix, TriangularLaxFolklore.matrix, hc] using h q q'

end IntegrableSystems.Simplex.TrackT.FixedDiagonalLaxFolklore
