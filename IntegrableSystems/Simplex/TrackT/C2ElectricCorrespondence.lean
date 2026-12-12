module

public import IntegrableSystems.Simplex.TrackT.ElectricScalarOneLocal

/-!
# Product-fibre exhaustion for the scalar-one electric embedding

Primary source: Konstantinou-Rizos, arXiv:2303.13333, pages 7--8, correspondence (22)
and maps (23)--(24). The generator is the scalar-one matrix actually displayed in the
six-by-six equation. The distinct page-9 scalar-q matrix remains refuted separately.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.C2ElectricCorrespondence

open LocalTetrahedron3x3 C2EmbeddingObstructions ElectricScalarOneLocal

variable {K : Type*} [Field K]

/-- The actual matrix equation uniquely determines all four output products on `D ≠ 0`. -/
theorem product_reconstruct (j a b c d u v w r : K) (hj : j ^ 2 = -1)
    (hD : a + c + a * b * c ≠ 0)
    (ho : LocalEquation shapeA
      (productEmbedding j a) (productEmbedding j b)
      (productEmbedding j c) (productEmbedding j d)
      (productEmbedding j u) (productEmbedding j v)
      (productEmbedding j w) (productEmbedding j r)) :
    (u, v, w, r) = (a * b / (a + c + a * b * c), a + c + a * b * c,
      b * c / (a + c + a * b * c), d) := by
  have he := (localEquation_shapeA_iff _ _ _ _ _ _ _ _).1 ho
  have hj0 : j ≠ 0 := fun h ↦ (by simp [h] at hj : False)
  have h9 : 1 - j * v = (1 - j * a) * (1 - j * c) + a * (1 - j * b) * c :=
    he.2.2.2.2.2.2.2.2.1
  have hv : j * v = j * (a + c + a * b * c) := by
    linear_combination -h9 - a * c * hj
  have hv' : v = a + c + a * b * c := mul_left_cancel₀ hj0 hv
  exact Prod.ext ((eq_div_iff hD).2 (by simpa only [hv'] using
    (show u * v = a * b from he.1)))
    (Prod.ext hv' (Prod.ext ((eq_div_iff hD).2 (by simpa only [hv', mul_comm] using
      (show v * w = b * c from he.2.2.2.2.2.2.2.2.2.2.1)))
      (by simpa only [mul_one] using (show r * 1 = d * 1 from he.2.2.2.2.2.2.1))))

/-- The actual pair-level equation is exactly equality of the four prescribed products. -/
theorem electric_local_iff_products (j : K) (hj : j ^ 2 = -1)
    (q o : Quadruple (Pair K)) (hD : electricDenom q.1 q.2.1 q.2.2.1 ≠ 0) :
    ElectricLocal j q o ↔ products o = productOutput q :=
  ⟨fun ho ↦ by
    simpa only [products, productOutput, electricDenom, mul_assoc] using
      product_reconstruct j (q.1.1 * q.1.2) (q.2.1.1 * q.2.1.2)
        (q.2.2.1.1 * q.2.2.1.2) (q.2.2.2.1 * q.2.2.2.2)
        (o.1.1 * o.1.2) (o.2.1.1 * o.2.1.2) (o.2.2.1.1 * o.2.2.1.2)
        (o.2.2.2.1 * o.2.2.2.2) hj
        (by simpa only [electricDenom, mul_assoc] using hD) ho,
    local_of_products j hj q o hD⟩

/-- Four nonzero scalar parameters. -/
def UnitParameters (s : Quadruple K) : Prop :=
  s.1 ≠ 0 ∧ s.2.1 ≠ 0 ∧ s.2.2.1 ≠ 0 ∧ s.2.2.2 ≠ 0

/-- Nonzero pair coordinates are equivalent to four nonzero pair products. -/
theorem pairTorus_iff_products (o : Quadruple (Pair K)) :
    PairTorus o ↔ UnitParameters (products o) := by
  simp [PairTorus, UnitParameters, products, and_assoc]

/-- The local equation forces every output pair coordinate nonzero on `ElectricRegular`. -/
theorem electric_output_torus_of_local (j : K) (hj : j ^ 2 = -1)
    (q o : Quadruple (Pair K)) (hq : ElectricRegular q) (ho : ElectricLocal j q o) :
    PairTorus o :=
  (pairTorus_iff_products o).2
    ((congrArg UnitParameters
      (((electric_local_iff_products j hj q o hq.2).1 ho).trans
        (electric23_products q hq).symm)).mpr
      ((pairTorus_iff_products (electric23 q)).1 (electric23_output_torus q hq)))

/-- The four free first coordinates in source correspondence (22). -/
def recover (o : Quadruple (Pair K)) : Quadruple K :=
  (o.1.1, o.2.1.1, o.2.2.1.1, o.2.2.2.1)

/-- Split the prescribed four products using the free first coordinates. -/
def electricLift (q : Quadruple (Pair K)) (s : Quadruple K) : Quadruple (Pair K) :=
  let p := productOutput q
  ((s.1, p.1 / s.1), (s.2.1, p.2.1 / s.2.1),
    (s.2.2.1, p.2.2.1 / s.2.2.1), (s.2.2.2, p.2.2.2 / s.2.2.2))

/-- The four parameters are recovered without chart hypotheses. -/
theorem recover_lift (q : Quadruple (Pair K)) (s : Quadruple K) :
    recover (electricLift q s) = s := rfl

/-- Every four-unit choice realizes exactly the required four products. -/
theorem electricLift_products (q : Quadruple (Pair K)) (s : Quadruple K)
    (hs : UnitParameters s) : products (electricLift q s) = productOutput q :=
  Prod.ext (mul_div_cancel₀ _ hs.1)
    (Prod.ext (mul_div_cancel₀ _ hs.2.1)
      (Prod.ext (mul_div_cancel₀ _ hs.2.2.1) (mul_div_cancel₀ _ hs.2.2.2)))

/-- Every four-unit choice solves the local equation when the electric denominator is nonzero. -/
theorem electricLift_local (j : K) (hj : j ^ 2 = -1)
    (q : Quadruple (Pair K)) (s : Quadruple K)
    (hD : electricDenom q.1 q.2.1 q.2.2.1 ≠ 0) (hs : UnitParameters s) :
    ElectricLocal j q (electricLift q s) :=
  local_of_products j hj q _ hD (electricLift_products q s hs)

/-- The first coordinates of a pair-torus output are four units. -/
theorem recover_units_of_torus (o : Quadruple (Pair K)) (ht : PairTorus o) :
    UnitParameters (recover o) :=
  ⟨ht.1, ht.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.2.1⟩

/-- Specified products and nonzero first coordinates recover all eight pair coordinates. -/
theorem reconstruct_of_products (q o : Quadruple (Pair K))
    (ho : products o = productOutput q) (hs : UnitParameters (recover o)) :
    o = electricLift q (recover o) :=
  let hu := congrArg (fun p : Quadruple K ↦ p.1) ho
  let hv := congrArg (fun p : Quadruple K ↦ p.2.1) ho
  let hw := congrArg (fun p : Quadruple K ↦ p.2.2.1) ho
  let hr := congrArg (fun p : Quadruple K ↦ p.2.2.2) ho
  Prod.ext (Prod.ext rfl ((eq_div_iff hs.1).2 ((mul_comm _ _).trans hu)))
    (Prod.ext (Prod.ext rfl ((eq_div_iff hs.2.1).2 ((mul_comm _ _).trans hv)))
      (Prod.ext (Prod.ext rfl ((eq_div_iff hs.2.2.1).2 ((mul_comm _ _).trans hw)))
        (Prod.ext rfl ((eq_div_iff hs.2.2.2).2 ((mul_comm _ _).trans hr)))))

/-- Every raw solution on the input chart is reconstructed from its four first coordinates. -/
theorem electric_reconstruct (j : K) (hj : j ^ 2 = -1)
    (q o : Quadruple (Pair K)) (hq : ElectricRegular q) (ho : ElectricLocal j q o) :
    o = electricLift q (recover o) :=
  reconstruct_of_products q o ((electric_local_iff_products j hj q o hq.2).1 ho)
    (recover_units_of_torus o (electric_output_torus_of_local j hj q o hq ho))

/-- The full embedded raw correspondence is exactly a four-unit family on the source input chart. -/
theorem electric_local_iff_exists_unique (j : K) (hj : j ^ 2 = -1)
    (q o : Quadruple (Pair K)) (hq : ElectricRegular q) :
    ElectricLocal j q o ↔ ∃! s : Quadruple K, UnitParameters s ∧ o = electricLift q s :=
  ⟨fun ho ↦ ⟨recover o,
    ⟨recover_units_of_torus o (electric_output_torus_of_local j hj q o hq ho),
      electric_reconstruct j hj q o hq ho⟩,
    fun s hs ↦ ((congrArg recover hs.2).trans (recover_lift q s)).symm⟩,
    fun ⟨s, ⟨hs, he⟩, _⟩ ↦ he.symm ▸ electricLift_local j hj q s hq.2 hs⟩

/-- The equivalent classification with the output pair torus explicitly imposed. -/
theorem electric_torus_iff_exists_unique (j : K) (hj : j ^ 2 = -1)
    (q o : Quadruple (Pair K)) (hq : ElectricRegular q) :
    ElectricLocal j q o ∧ PairTorus o ↔
      ∃! s : Quadruple K, UnitParameters s ∧ o = electricLift q s :=
  ⟨fun h ↦ (electric_local_iff_exists_unique j hj q o hq).1 h.1,
    fun h ↦
      let ho := (electric_local_iff_exists_unique j hj q o hq).2 h
      ⟨ho, electric_output_torus_of_local j hj q o hq ho⟩⟩

/-- Distinct four-parameter tuples give distinct pair outputs, even before imposing charts. -/
theorem electricLift_injective (q : Quadruple (Pair K)) :
    Function.Injective (electricLift q) :=
  fun s t h ↦ (recover_lift q s).symm.trans ((congrArg recover h).trans (recover_lift q t))

/-- The four literal supplements in the proof of Theorem 5.1 select exactly map (23). -/
theorem electric23_selection_iff (j : K) (hj : j ^ 2 = -1)
    (q o : Quadruple (Pair K)) (hq : ElectricRegular q) :
    ElectricLocal j q o ∧ recover o = (q.2.1.1, q.1.1, q.2.2.2.1, q.2.2.1.1) ↔
      o = electric23 q :=
  ⟨fun h ↦ (electric_reconstruct j hj q o hq h.1).trans
    ((congrArg (electricLift q) h.2).trans
      (electric_reconstruct j hj q (electric23 q) hq (electric23_local j hj q hq)).symm),
    fun h ↦ h.symm ▸ ⟨electric23_local j hj q hq, rfl⟩⟩

/-- The second four-supplement choice in the source selects exactly map (24). -/
theorem electric24_selection_iff (j : K) (hj : j ^ 2 = -1)
    (q o : Quadruple (Pair K)) (hq : ElectricRegular q) :
    ElectricLocal j q o ∧ recover o = (q.1.1 * q.2.1.1, 1, q.2.2.2.1, q.2.2.1.1) ↔
      o = electric24 q :=
  ⟨fun h ↦ (electric_reconstruct j hj q o hq h.1).trans
    ((congrArg (electricLift q) h.2).trans
      (electric_reconstruct j hj q (electric24 q) hq (electric24_local j hj q hq)).symm),
    fun h ↦ h.symm ▸ ⟨electric24_local j hj q hq, rfl⟩⟩

/-- A concrete complex source-chart control with all four free parameters equal to one. -/
theorem electric_family_control :
    Complex.I ^ 2 = (-1 : ℂ) ∧ ElectricRegular (electricOnes (K := ℂ)) ∧
      ElectricLocal Complex.I electricOnes (electricLift electricOnes (1, 1, 1, 1)) ∧
      PairTorus (electricLift (electricOnes (K := ℂ)) (1, 1, 1, 1)) :=
  let hq : ElectricRegular (electricOnes (K := ℂ)) := electric_regular_control
  let ho := electricLift_local Complex.I Complex.I_sq electricOnes (1, 1, 1, 1)
    hq.2 (by norm_num [UnitParameters])
  ⟨Complex.I_sq, hq, ho, electric_output_torus_of_local Complex.I Complex.I_sq _ _ hq ho⟩

end IntegrableSystems.Simplex.TrackT.C2ElectricCorrespondence
