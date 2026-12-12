module

public import IntegrableSystems.Simplex.TrackT.RegularConstantDeterminantLax
public import IntegrableSystems.Simplex.TrackT.LastStarLaxEmbedding

/-!
# Coordinate graphs and recovery for shared Lax families

A fixed nonzero lower-right entry lets the last product row recover three
lower-left entries. If that coordinate determines the whole block, right
cancellation and original local uniqueness give the tetrahedron equation.
The determinant may vary. This covers every invertible parametrized curve
`[[a(t),b(t)],[t,d]]` with `d ≠ 0`.

For `[[κ + b*c, b], [c, 1]]`, either coordinate graph direction suffices,
including vanishing upper-left entries. Carrier labels need not be injective
or finite. The original global local iff remains an explicit hypothesis.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.GraphLaxRecovery

open Matrix GroupTetrahedronMaps RefactorizationPrinciple LaxEmbeddingBridge
open InvertibleLaxEmbedding RegularConstantDeterminantLax LaxOutputSeparation

variable {K X : Type*} [Field K]

/-- If the upper-right coordinate determines the lower-left coordinate, the
original local iff implies TE, including every zero-upper-left stratum. -/
theorem tetrahedron_of_upper_graph (κ : K) (hκ : κ ≠ 0) (b c : X → K)
    (hgraph : ∀ x y, b x = b y → c x = c y) (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation (fun x ↦ matrix κ (b x) (c x)) q q' ↔ q' = R q) :
    IsTetrahedronMap R := by
  apply tetrahedron_of_matrix_star_recovery _ R
    (fun x ↦ (det_matrix κ (b x) (c x)).trans_ne hκ) h
  exact fun s t hp ↦
    let ⟨h0, h1, h3⟩ := upper_right_star_recovery κ hκ b c s t hp
    ⟨congrArg₂ (matrix κ) h0 (hgraph _ _ h0),
      congrArg₂ (matrix κ) h1 (hgraph _ _ h1),
      congrArg₂ (matrix κ) h3 (hgraph _ _ h3)⟩

/-- A fixed lower-right entry makes the final row determine three lower-left
entries. The other three entries may vary without any relation. -/
theorem forward_last_row (A : X → Matrix (Fin 2) (Fin 2) K) (d : K)
    (hd : ∀ x, A x 1 1 = d) (s : State X) (j : Fin 4) :
    canonicalProduct (factor A) s 3 j =
      ![A (s 3) 1 0, d * A (s 4) 1 0, d ^ 2 * A (s 5) 1 0, d ^ 3] j := by
  fin_cases j <;> simp [canonicalProduct, word, factor, planeFactor,
    Matrix.mul_apply, Fin.sum_univ_succ, hd] <;> ring

/-- The three lower-left entries at the final vertex are recovered without any
nonvanishing condition on the upper-left entries or on the determinant. -/
theorem lower_left_last_star_recovery (A : X → Matrix (Fin 2) (Fin 2) K)
    (d : K) (hd : d ≠ 0) (hconst : ∀ x, A x 1 1 = d) (s t : State X)
    (hp : canonicalProduct (factor A) s = canonicalProduct (factor A) t) :
    A (s 3) 1 0 = A (t 3) 1 0 ∧ A (s 4) 1 0 = A (t 4) 1 0 ∧
      A (s 5) 1 0 = A (t 5) 1 0 := by
  have hf (j : Fin 4) := congrArg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M 3 j) hp
  simp only [forward_last_row A d hconst] at hf
  exact ⟨hf 0, mul_left_cancel₀ hd (hf 1), mul_left_cancel₀ (pow_ne_zero 2 hd) (hf 2)⟩

/-- A constant nonzero lower-right entry and matrix recovery from the lower-left
coordinate imply TE for every invertible family. Determinants may vary. -/
theorem tetrahedron_of_lower_coordinate (A : X → Matrix (Fin 2) (Fin 2) K)
    (d : K) (hd : d ≠ 0) (hconst : ∀ x, A x 1 1 = d)
    (hdet : ∀ x, (A x).det ≠ 0)
    (hgraph : ∀ x y, A x 1 0 = A y 1 0 → A x = A y)
    (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation A q q' ↔ q' = R q) : IsTetrahedronMap R := by
  apply tetrahedron_of_matrix_last_star_recovery A R hdet h
  exact fun s t hp ↦
    let ⟨h3, h4, h5⟩ := lower_left_last_star_recovery A d hd hconst s t hp
    ⟨hgraph _ _ h3, hgraph _ _ h4, hgraph _ _ h5⟩

/-- An arbitrary parametrized curve `[[a(t),b(t)],[t,d]]` satisfies the
implication on any carrier of parameter values where its matrices are invertible. -/
theorem tetrahedron_of_lower_parameter (a b : K → K) (c : X → K)
    (d : K) (hd : d ≠ 0)
    (hdet : ∀ x, a (c x) * d - b (c x) * c x ≠ 0)
    (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation (fun x ↦ !![a (c x), b (c x); c x, d]) q q' ↔
      q' = R q) : IsTetrahedronMap R :=
  tetrahedron_of_lower_coordinate _ d hd (fun _ ↦ rfl)
    (fun x ↦ by simpa [Matrix.det_fin_two] using hdet x)
    (fun _ _ he ↦ congrArg (fun t : K ↦ !![a t, b t; t, d]) he) R h

/-- The lower-coordinate graph case of the constant-determinant family also
includes vanishing upper-left entries, over every field and arbitrary carrier. -/
theorem tetrahedron_of_lower_graph (κ : K) (hκ : κ ≠ 0) (b c : X → K)
    (hgraph : ∀ x y, c x = c y → b x = b y) (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation (fun x ↦ matrix κ (b x) (c x)) q q' ↔ q' = R q) :
    IsTetrahedronMap R :=
  tetrahedron_of_lower_coordinate _ 1 one_ne_zero (fun _ ↦ rfl)
    (fun x ↦ (det_matrix κ (b x) (c x)).trans_ne hκ)
    (fun x y he ↦ congrArg₂ (matrix κ) (hgraph x y he) he) R h

end IntegrableSystems.Simplex.TrackT.GraphLaxRecovery
