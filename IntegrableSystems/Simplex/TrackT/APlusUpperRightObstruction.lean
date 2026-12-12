module

public import IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3

/-!
# A named support obstruction: shape A plus its upper-right entry

The shape is `[[a,b,c],[d,e,0],[0,0,f]]`, with the same six-entry support
in all eight factors of the actual local tetrahedron equation. The global
matrix entry (4,3), in source indexing, forces the input product `x_c*y_d*z_e`
to vanish. This excludes its nonzero input chart only; it is not a support
classification or a decomposition of the full 72-variable incidence ideal.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.APlusUpperRightObstruction

open LocalTetrahedron3x3

variable {K : Type*} [CommRing K]

/-- The six-entry support obtained by adding position `(1,3)` to source shape A. -/
def shape (x : Fin 6 → K) : Matrix (Fin 3) (Fin 3) K :=
  !![x 0, x 1, x 2; x 3, x 4, 0; 0, 0, x 5]

/-- The specified entry of the forward output product is identically zero. -/
theorem left_entry43 (u v w r : Fin 6 → K) :
    (emb123 (shape u) * emb145 (shape v) * emb246 (shape w) * emb356 (shape r)) 3 2 = 0 := by
  simp [shape, emb123, emb145, emb246, emb356, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The same entry of the reverse input product is the explicit three-input monomial. -/
theorem right_entry43 (x y z t : Fin 6 → K) :
    (emb356 (shape t) * emb246 (shape z) * emb145 (shape y) * emb123 (shape x)) 3 2 =
      x 2 * y 3 * z 4 := by
  simp [shape, emb123, emb145, emb246, emb356, Matrix.mul_apply, Fin.sum_univ_succ,
    mul_assoc, mul_comm]

/-- Every actual refactorization with this support satisfies the input obstruction. -/
theorem input_product_zero (x y z t u v w r : Fin 6 → K)
    (h : LocalEquation shape x y z t u v w r) : x 2 * y 3 * z 4 = 0 := by
  have he := congrArg (fun m : Matrix (Fin 6) (Fin 6) K ↦ m 3 2) h
  rw [left_entry43, right_entry43] at he
  exact he.symm

/-- Inputs with nonzero obstruction product admit no output quadruple on this support. -/
theorem no_solution (x y z t : Fin 6 → K) (hp : x 2 * y 3 * z 4 ≠ 0) :
    ¬ ∃ u v w r : Fin 6 → K, LocalEquation shape x y z t u v w r := by
  rintro ⟨u, v, w, r, h⟩
  exact hp (input_product_zero x y z t u v w r h)

/-- The all-ones six-entry inputs supply a concrete obstruction over every nontrivial ring. -/
theorem ones_no_solution [Nontrivial K] :
    ¬ ∃ u v w r : Fin 6 → K,
      LocalEquation shape (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) u v w r :=
  no_solution _ _ _ _ (by simp)

/-- Over a ring without zero divisors, every solution lies on one of three input hyperplanes. -/
theorem input_zero_branches [NoZeroDivisors K] (x y z t u v w r : Fin 6 → K)
    (h : LocalEquation shape x y z t u v w r) : x 2 = 0 ∨ y 3 = 0 ∨ z 4 = 0 := by
  simpa only [mul_eq_zero, or_assoc] using input_product_zero x y z t u v w r h

/-- Setting the added coordinate to zero includes each original shape-A factor. -/
def includeA (x : Fin 5 → K) : Fin 6 → K := ![x 0, x 1, 0, x 2, x 3, x 4]

/-- The inclusion agrees with the already verified original shape-A matrix. -/
theorem shape_includeA (x : Fin 5 → K) : shape (includeA x) = shapeA x := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Deleting the added coordinate in all eight factors recovers exactly the original relation. -/
theorem equation_includeA_iff (x y z t u v w r : Fin 5 → K) :
    LocalEquation shape (includeA x) (includeA y) (includeA z) (includeA t)
      (includeA u) (includeA v) (includeA w) (includeA r) ↔
      LocalEquation shapeA x y z t u v w r := by
  simp only [LocalEquation, shape_includeA]

end IntegrableSystems.Simplex.TrackT.APlusUpperRightObstruction
