module

public import IntegrableSystems.Simplex.TrackT.C2EmbeddingObstructions

/-!
# The electric maps and the page-7 scalar-one generator

Konstantinou-Rizos, arXiv:2303.13333, page 7 and the page-8 six-by-six
extensions use scalar block one. This file verifies that embedding against
the literal maps (23) and (24), separately from the refuted scalar-q matrix
on page 9. Only the actual local matrix equation is asserted here.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.ElectricScalarOneLocal

open LocalTetrahedron3x3 C2EmbeddingObstructions

variable {K : Type*} [Field K]

/-- The scalar-one block depends only on a single electric product coordinate. -/
def productEmbedding (j a : K) : Fin 5 → K := ![a, 1 + j * a, 1 - j * a, a, 1]

/-- The page-7 generator, which depends on the pair through its product. -/
def electricEmbedding (j : K) (x : Pair K) : Fin 5 → K :=
  productEmbedding j (x.1 * x.2)

/-- The electric three-product formula solves the actual local matrix relation. -/
theorem product_local (j a b c d : K) (hj : j ^ 2 = -1)
    (hD : a + c + a * b * c ≠ 0) :
    LocalEquation shapeA
      (productEmbedding j a) (productEmbedding j b)
      (productEmbedding j c) (productEmbedding j d)
      (productEmbedding j (a * b / (a + c + a * b * c)))
      (productEmbedding j (a + c + a * b * c))
      (productEmbedding j (b * c / (a + c + a * b * c)))
      (productEmbedding j d) := by
  simp only [localEquation_shapeA_iff, CorrA, productEmbedding, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hD]
  ring_nf
  simp only [show j ^ 3 = -j by rw [pow_succ, hj]; ring, hj]
  ring_nf
  trivial

/-- The four pair products, retaining the input and output order. -/
def products (q : Quadruple (Pair K)) : Quadruple K :=
  (q.1.1 * q.1.2, q.2.1.1 * q.2.1.2, q.2.2.1.1 * q.2.2.1.2,
    q.2.2.2.1 * q.2.2.2.2)

/-- The product-level output shared by the two literal pair maps. -/
def productOutput (q : Quadruple (Pair K)) : Quadruple K :=
  let p := products q
  let d := electricDenom q.1 q.2.1 q.2.2.1
  (p.1 * p.2.1 / d, d, p.2.1 * p.2.2.1 / d, p.2.2.2)

/-- Formula (23) projects to the electric product map on its stated chart. -/
theorem electric23_products (q : Quadruple (Pair K)) (h : ElectricRegular q) :
    products (electric23 q) = productOutput q := by
  rcases q with ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩, ⟨t₁, t₂⟩⟩
  rcases h with ⟨⟨hx₁, hx₂, hy₁, hy₂, hz₁, hz₂, ht₁, ht₂⟩, hD⟩
  dsimp [products, electric23, productOutput]
  field_simp [hx₁, ht₁, hz₁, hD]

/-- Formula (24) has the same product output on the common chart. -/
theorem electric24_products (q : Quadruple (Pair K)) (h : ElectricRegular q) :
    products (electric24 q) = productOutput q := by
  rcases q with ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩, ⟨t₁, t₂⟩⟩
  rcases h with ⟨⟨hx₁, hx₂, hy₁, hy₂, hz₁, hz₂, ht₁, ht₂⟩, hD⟩
  dsimp [products, electric24, productOutput]
  field_simp [ht₁, hz₁, hD]

/-- The actual local matrix equation for the page-7 scalar-one embedding. -/
def ElectricLocal (j : K) (q o : Quadruple (Pair K)) : Prop :=
  LocalEquation shapeA
    (electricEmbedding j q.1) (electricEmbedding j q.2.1)
    (electricEmbedding j q.2.2.1) (electricEmbedding j q.2.2.2)
    (electricEmbedding j o.1) (electricEmbedding j o.2.1)
    (electricEmbedding j o.2.2.1) (electricEmbedding j o.2.2.2)

/-- Any pair lift with the four specified products solves the local equation. -/
theorem local_of_products (j : K) (hj : j ^ 2 = -1) (q o : Quadruple (Pair K))
    (hD : electricDenom q.1 q.2.1 q.2.2.1 ≠ 0)
    (ho : products o = productOutput q) : ElectricLocal j q o := by
  have h₁ := congrArg (fun p : Quadruple K ↦ p.1) ho
  have h₂ := congrArg (fun p : Quadruple K ↦ p.2.1) ho
  have h₃ := congrArg (fun p : Quadruple K ↦ p.2.2.1) ho
  have h₄ := congrArg (fun p : Quadruple K ↦ p.2.2.2) ho
  dsimp [products, productOutput] at h₁ h₂ h₃ h₄
  simp only [ElectricLocal, electricEmbedding, h₁, h₂, h₃, h₄]
  simpa only [electricDenom, mul_assoc] using product_local j
    (q.1.1 * q.1.2) (q.2.1.1 * q.2.1.2) (q.2.2.1.1 * q.2.2.1.2)
    (q.2.2.2.1 * q.2.2.2.2) hj (by simpa only [electricDenom, mul_assoc] using hD)

/-- Literal electric map (23) refactorizes the page-7 scalar-one generator. -/
theorem electric23_local (j : K) (hj : j ^ 2 = -1)
    (q : Quadruple (Pair K)) (h : ElectricRegular q) :
    ElectricLocal j q (electric23 q) :=
  local_of_products j hj q (electric23 q) h.2 (electric23_products q h)

/-- Literal electric map (24) refactorizes the same scalar-one generator. -/
theorem electric24_local (j : K) (hj : j ^ 2 = -1)
    (q : Quadruple (Pair K)) (h : ElectricRegular q) :
    ElectricLocal j q (electric24 q) :=
  local_of_products j hj q (electric24 q) h.2 (electric24_products q h)

/-- The generator identifies exactly the pairs with equal product. -/
theorem electricEmbedding_eq_iff (j : K) (x y : Pair K) :
    electricEmbedding j x = electricEmbedding j y ↔ x.1 * x.2 = y.1 * y.2 := by
  constructor
  · intro h
    exact congrFun h 0
  · intro h
    simp only [electricEmbedding, h]

/-- Multiplicative pair gauge is invisible to the scalar-one generator. -/
theorem electricEmbedding_gauge (j a : K) (ha : a ≠ 0) (x : Pair K) :
    electricEmbedding j (a * x.1, x.2 / a) = electricEmbedding j x := by
  apply (electricEmbedding_eq_iff j _ _).2
  dsimp
  field_simp [ha]

/-- Even on nonzero pairs, the characteristic-zero generator is not injective. -/
theorem electricEmbedding_not_injOn [CharZero K] (j : K) :
    ¬ Set.InjOn (electricEmbedding j) {x : Pair K | x.1 ≠ 0 ∧ x.2 ≠ 0} := by
  intro h
  have he := h (x₁ := ((1 : K), 2)) (x₂ := (2, 1)) (by norm_num) (by norm_num)
    ((electricEmbedding_eq_iff j _ _).2 (by norm_num))
  norm_num at he

/-- Formula (23) sends the recorded input chart to nonzero output pairs. -/
theorem electric23_output_torus (q : Quadruple (Pair K)) (h : ElectricRegular q) :
    PairTorus (electric23 q) := by
  rcases q with ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩, ⟨t₁, t₂⟩⟩
  rcases h with ⟨⟨hx₁, hx₂, hy₁, hy₂, hz₁, hz₂, ht₁, ht₂⟩, hD⟩
  simp [PairTorus, electric23, hx₁, hx₂, hy₁, hy₂, hz₁, hz₂, ht₁, ht₂, hD]

/-- Formula (24) also has nonzero output pairs on the common chart. -/
theorem electric24_output_torus (q : Quadruple (Pair K)) (h : ElectricRegular q) :
    PairTorus (electric24 q) := by
  rcases q with ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩, ⟨t₁, t₂⟩⟩
  rcases h with ⟨⟨hx₁, hx₂, hy₁, hy₂, hz₁, hz₂, ht₁, ht₂⟩, hD⟩
  simp [PairTorus, electric24, hx₁, hx₂, hy₁, hy₂, hz₁, hz₂, ht₁, ht₂, hD]

end IntegrableSystems.Simplex.TrackT.ElectricScalarOneLocal
