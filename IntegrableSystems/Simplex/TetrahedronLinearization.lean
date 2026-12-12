module

public import IntegrableSystems.Simplex.QuantumTetrahedron
public import IntegrableSystems.Simplex.TGL2Finite.FiniteField

/-!
# Linearization, RLL equivalence, and quantum tetrahedron counterexamples (`prop:linearization`)

Formalizes Proposition `prop:linearization` of `docs/paper/tetrahedron-refactorization.tex`:

1. **RLL formulation on `K³ ⊗ (Triple X →₀ K)` (`L12`, `L13`, `L23`, `auxExtend`, `SatisfiesRLL`):**
   - `satisfiesRLL_iff_coeff`: over any commutative ring `K`, a linear operator
     `T : (Triple X →₀ K) →ₗ[K] (Triple X →₀ K)` satisfies the RLL relation
     `L₁₂ L₁₃ L₂₃ (I ⊗ T) = (I ⊗ T) L₂₃ L₁₃ L₁₂` if and only if every matrix coefficient
     `r_{p, q} = T (single q 1) p` annihilates
     `A₁₂(p₁) A₁₃(p₂) A₂₃(p₃) - A₂₃(q₃) A₁₃(q₂) A₁₂(q₁)`.
   - `satisfiesRLL_iff_localEquation`: over an integral domain `K`, `SatisfiesRLL A T` holds iff
     every nonzero matrix coefficient `(p, q)` solves `LocalEquation A q p`.
   - `weightedOp_satisfiesRLL` (`prop:linearization`(i), forward): whenever `R` chooses solutions
     of the local equation, every weighted operator `ℛᶜ : e_q ↦ c(q) e_{R(q)}` satisfies RLL.
   - `eq_weightedOp_of_satisfiesRLL` & `satisfiesRLL_iff_exists_weightedOp`
     (`prop:linearization`(i), converse): under local uniqueness, every linear operator satisfying
     RLL has the form `ℛᶜ` for a unique weight function `c : Triple X → K`.

2. **Quantum vs. functional tetrahedron equation (`prop:linearization`(ii)):**
   - `untwisted_quantumTE_iff_isTetrahedronMap`: over any nontrivial commutative ring `K`, the
     unweighted operator `ℛ = ℛ¹` satisfies the quantum tetrahedron equation iff `R` satisfies
     the functional tetrahedron equation `IsTetrahedronMap R`.
   - `weighted_quantumTE_iff_isTetrahedronMap_and_cocycle`: over an integral domain `K` and any
     everywhere-nonzero weighting `c`, `ℛᶜ` satisfies the quantum tetrahedron equation iff `R` is
     a functional tetrahedron map and `c` is a tetrahedral cocycle.
   - `not_weighted_quantumTE_of_not_isTetrahedronMap`: if `R` fails the functional tetrahedron
     equation, then every everywhere-nonzero weighting `c` also fails the quantum tetrahedron
     equation.

3. **Finite `F₄`-realized quantum counterexample (`exists_rll_counterexample_galoisField_four`):**
   Instantiates `prop:linearization` on the 12-matrix upper-triangular `F₄` family of
   `TGL2Finite.exists_twelve_matrices_galoisField_four` (and any field containing `F₄`).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TetrahedronLinearization

open Matrix GroupTetrahedronMaps RefactorizationPrinciple TrackT.LaxEmbeddingBridge QuantumTetrahedron

section RLL

variable {K X : Type*} [CommRing K]

/-- Diagonal `L`-operator `L₁₂ = ∑_x A₁₂(x) ⊗ E_{xx} ⊗ I ⊗ I` on `K³ ⊗ (Triple X →₀ K)`. -/
noncomputable def L12 (A : X → Matrix (Fin 2) (Fin 2) K) :
    (Fin 3 × Triple X →₀ K) →ₗ[K] (Fin 3 × Triple X →₀ K) :=
  Finsupp.linearCombination K fun aq ↦
    ∑ i : Fin 3, emb12 (A aq.2.1) i aq.1 • Finsupp.single (i, aq.2) (1 : K)

/-- Diagonal `L`-operator `L₁₃ = ∑_x A₁₃(x) ⊗ I ⊗ E_{xx} ⊗ I` on `K³ ⊗ (Triple X →₀ K)`. -/
noncomputable def L13 (A : X → Matrix (Fin 2) (Fin 2) K) :
    (Fin 3 × Triple X →₀ K) →ₗ[K] (Fin 3 × Triple X →₀ K) :=
  Finsupp.linearCombination K fun aq ↦
    ∑ i : Fin 3, emb13 (A aq.2.2.1) i aq.1 • Finsupp.single (i, aq.2) (1 : K)

/-- Diagonal `L`-operator `L₂₃ = ∑_x A₂₃(x) ⊗ I ⊗ I ⊗ E_{xx}` on `K³ ⊗ (Triple X →₀ K)`. -/
noncomputable def L23 (A : X → Matrix (Fin 2) (Fin 2) K) :
    (Fin 3 × Triple X →₀ K) →ₗ[K] (Fin 3 × Triple X →₀ K) :=
  Finsupp.linearCombination K fun aq ↦
    ∑ i : Fin 3, emb23 (A aq.2.2.2) i aq.1 • Finsupp.single (i, aq.2) (1 : K)

/-- Extension `I_{K³} ⊗ T` of a linear operator `T` on `Triple X →₀ K` to `K³ ⊗ (Triple X →₀ K)`. -/
noncomputable def auxExtend (T : (Triple X →₀ K) →ₗ[K] (Triple X →₀ K)) :
    (Fin 3 × Triple X →₀ K) →ₗ[K] (Fin 3 × Triple X →₀ K) :=
  Finsupp.linearCombination K fun aq ↦ (T (Finsupp.single aq.2 1)).mapDomain (Prod.mk aq.1)

/-- The weighted linearized map `ℛᶜ : e_q ↦ c(q) e_{R(q)}` on `Triple X →₀ K`. -/
noncomputable def weightedOp (R : Triple X → Triple X) (c : Triple X → K) :
    (Triple X →₀ K) →ₗ[K] (Triple X →₀ K) :=
  Finsupp.linearCombination K fun q ↦ c q • Finsupp.single (R q) (1 : K)

/-- The RLL relation `L₁₂ L₁₃ L₂₃ (I ⊗ T) = (I ⊗ T) L₂₃ L₁₃ L₁₂`. -/
def SatisfiesRLL (A : X → Matrix (Fin 2) (Fin 2) K)
    (T : (Triple X →₀ K) →ₗ[K] (Triple X →₀ K)) : Prop :=
  L12 A ∘ₗ L13 A ∘ₗ L23 A ∘ₗ auxExtend T = auxExtend T ∘ₗ L23 A ∘ₗ L13 A ∘ₗ L12 A

private theorem L12_single (A : X → Matrix (Fin 2) (Fin 2) K) (a : Fin 3) (q : Triple X) (r : K) :
    L12 A (Finsupp.single (a, q) r) =
      ∑ i : Fin 3, (r * emb12 (A q.1) i a) • Finsupp.single (i, q) (1 : K) := by
  simp [L12, Finsupp.linearCombination_single, Finset.smul_sum]

private theorem L13_single (A : X → Matrix (Fin 2) (Fin 2) K) (a : Fin 3) (q : Triple X) (r : K) :
    L13 A (Finsupp.single (a, q) r) =
      ∑ i : Fin 3, (r * emb13 (A q.2.1) i a) • Finsupp.single (i, q) (1 : K) := by
  simp [L13, Finsupp.linearCombination_single, Finset.smul_sum]

private theorem L23_single (A : X → Matrix (Fin 2) (Fin 2) K) (a : Fin 3) (q : Triple X) (r : K) :
    L23 A (Finsupp.single (a, q) r) =
      ∑ i : Fin 3, (r * emb23 (A q.2.2) i a) • Finsupp.single (i, q) (1 : K) := by
  simp [L23, Finsupp.linearCombination_single, Finset.smul_sum]

private theorem auxExtend_single (T : (Triple X →₀ K) →ₗ[K] (Triple X →₀ K))
    (a : Fin 3) (q : Triple X) (r : K) :
    auxExtend T (Finsupp.single (a, q) r) =
      r • (T (Finsupp.single q 1)).mapDomain (Prod.mk a) := by
  simp [auxExtend, Finsupp.linearCombination_single]

theorem weightedOp_single (R : Triple X → Triple X) (c : Triple X → K) (q : Triple X) (r : K) :
    weightedOp R c (Finsupp.single q r) = Finsupp.single (R q) (r * c q) := by
  simp [weightedOp, Finsupp.linearCombination_single, Finsupp.smul_single]

private theorem fwdL_single (A : X → Matrix (Fin 2) (Fin 2) K) (a : Fin 3) (q : Triple X) :
    (L12 A ∘ₗ L13 A ∘ₗ L23 A) (Finsupp.single (a, q) (1 : K)) =
      ∑ i : Fin 3,
        (emb12 (A q.1) * emb13 (A q.2.1) * emb23 (A q.2.2)) i a • Finsupp.single (i, q) (1 : K) := by
  classical
  simp only [LinearMap.comp_apply, L23_single, one_mul, map_sum, map_smul, L13_single, L12_single]
  ext ⟨i, p⟩
  simp only [Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finsupp.single_apply, Prod.mk.injEq]
  by_cases hp : q = p
  · subst hp
    simp only [and_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  · simp [hp]

private theorem revL_single (A : X → Matrix (Fin 2) (Fin 2) K) (a : Fin 3) (q : Triple X) :
    (L23 A ∘ₗ L13 A ∘ₗ L12 A) (Finsupp.single (a, q) (1 : K)) =
      ∑ i : Fin 3,
        (emb23 (A q.2.2) * emb13 (A q.2.1) * emb12 (A q.1)) i a • Finsupp.single (i, q) (1 : K) := by
  classical
  simp only [LinearMap.comp_apply, L12_single, one_mul, map_sum, map_smul, L13_single, L23_single]
  ext ⟨i, p⟩
  simp only [Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finsupp.single_apply, Prod.mk.injEq]
  by_cases hp : q = p
  · subst hp
    simp only [and_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  · simp [hp]

private theorem mapDomain_eq_sum_single (f : Triple X →₀ K) (a : Fin 3) :
    f.mapDomain (Prod.mk a) = ∑ p ∈ f.support, f p • Finsupp.single (a, p) (1 : K) := by
  classical
  ext ⟨i, p⟩
  simp only [Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finsupp.single_apply, Prod.mk.injEq]
  by_cases hi : a = i
  · subst hi
    rw [Finsupp.mapDomain_apply_of_injective (Prod.mk_right_injective a)]
    simp only [true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    split_ifs with hp
    · rfl
    · exact Finsupp.notMem_support_iff.mp hp
  · have h0 : (f.mapDomain (Prod.mk a)) (i, p) = 0 := by
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨q, hq⟩
      exact hi (Prod.mk.inj hq).1
    simp [hi, h0]

private theorem rll_lhs_eval (A : X → Matrix (Fin 2) (Fin 2) K)
    (T : (Triple X →₀ K) →ₗ[K] (Triple X →₀ K))
    (a i : Fin 3) (q p : Triple X) :
    (L12 A ∘ₗ L13 A ∘ₗ L23 A ∘ₗ auxExtend T) (Finsupp.single (a, q) (1 : K)) (i, p) =
      T (Finsupp.single q 1) p *
        (emb12 (A p.1) * emb13 (A p.2.1) * emb23 (A p.2.2)) i a := by
  classical
  change (L12 A ∘ₗ L13 A ∘ₗ L23 A) (auxExtend T (Finsupp.single (a, q) 1)) (i, p) = _
  rw [auxExtend_single, one_smul, mapDomain_eq_sum_single, map_sum]
  simp only [map_smul, fwdL_single, Finsupp.coe_finsetSum, Finsupp.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, Prod.mk.injEq]
  have hinner : ∀ x : Triple X,
      (∑ j : Fin 3, (emb12 (A x.1) * emb13 (A x.2.1) * emb23 (A x.2.2)) j a *
        if j = i ∧ x = p then (1 : K) else 0) =
      if x = p then (emb12 (A p.1) * emb13 (A p.2.1) * emb23 (A p.2.2)) i a else 0 := by
    intro x
    by_cases hx : x = p
    · subst hx
      simp
    · simp [hx]
  simp_rw [hinner]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq']
  split_ifs with hp
  · rfl
  · rw [Finsupp.notMem_support_iff.mp hp, zero_mul]

private theorem rll_rhs_eval (A : X → Matrix (Fin 2) (Fin 2) K)
    (T : (Triple X →₀ K) →ₗ[K] (Triple X →₀ K))
    (a i : Fin 3) (q p : Triple X) :
    (auxExtend T ∘ₗ L23 A ∘ₗ L13 A ∘ₗ L12 A) (Finsupp.single (a, q) (1 : K)) (i, p) =
      T (Finsupp.single q 1) p *
        (emb23 (A q.2.2) * emb13 (A q.2.1) * emb12 (A q.1)) i a := by
  classical
  change auxExtend T ((L23 A ∘ₗ L13 A ∘ₗ L12 A) (Finsupp.single (a, q) 1)) (i, p) = _
  rw [revL_single, map_sum]
  simp only [map_smul, auxExtend_single, one_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ j : Fin 3,
      (T (Finsupp.single q 1)).mapDomain (Prod.mk j) (i, p) =
        if j = i then T (Finsupp.single q 1) p else 0 := by
    intro j
    split_ifs with hj
    · subst hj
      exact Finsupp.mapDomain_apply_of_injective (Prod.mk_right_injective j) _ _
    · rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨r, hr⟩
      exact hj (Prod.mk.inj hr).1
  simp_rw [hterm]
  simp [mul_comm]

/-- **Coefficient characterization of the RLL relation.**
Over any commutative ring `K`, `T` satisfies RLL if and only if for all `p, q : Triple X`,
`r_{p, q} • (A₁₂(p₁) A₁₃(p₂) A₂₃(p₃) - A₂₃(q₃) A₁₃(q₂) A₁₂(q₁)) = 0`. -/
theorem satisfiesRLL_iff_coeff (A : X → Matrix (Fin 2) (Fin 2) K)
    (T : (Triple X →₀ K) →ₗ[K] (Triple X →₀ K)) :
    SatisfiesRLL A T ↔
      ∀ q p : Triple X,
        T (Finsupp.single q 1) p •
          (emb12 (A p.1) * emb13 (A p.2.1) * emb23 (A p.2.2) -
            emb23 (A q.2.2) * emb13 (A q.2.1) * emb12 (A q.1)) = 0 := by
  constructor
  · intro h q p
    ext i a
    have heq := congrFun (congrArg DFunLike.coe
      (congrFun (congrArg DFunLike.coe h) (Finsupp.single (a, q) 1))) (i, p)
    rw [rll_lhs_eval, rll_rhs_eval] at heq
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul]
    rw [mul_sub, sub_eq_zero]
    exact heq
  · intro h
    refine Finsupp.lhom_ext' fun ⟨a, q⟩ ↦ LinearMap.ext_ring ?_
    change (L12 A ∘ₗ L13 A ∘ₗ L23 A ∘ₗ auxExtend T) (Finsupp.single (a, q) 1) =
      (auxExtend T ∘ₗ L23 A ∘ₗ L13 A ∘ₗ L12 A) (Finsupp.single (a, q) 1)
    ext ⟨i, p⟩
    rw [rll_lhs_eval, rll_rhs_eval]
    have hij := congrFun (congrFun (h q p) i) a
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul] at hij
    rwa [mul_sub, sub_eq_zero] at hij

/-- Over an integral domain `K`, `T` satisfies RLL if and only if every nonzero matrix entry
`(p, q)` solves the local equation `LocalEquation A q p`. -/
theorem satisfiesRLL_iff_localEquation [IsDomain K] (A : X → Matrix (Fin 2) (Fin 2) K)
    (T : (Triple X →₀ K) →ₗ[K] (Triple X →₀ K)) :
    SatisfiesRLL A T ↔
      ∀ q p : Triple X, T (Finsupp.single q 1) p ≠ 0 → LocalEquation A q p := by
  simp only [satisfiesRLL_iff_coeff, smul_eq_zero, sub_eq_zero, or_iff_not_imp_left,
    LocalEquation]

/-- **Proposition `prop:linearization`(i), forward direction.**
If `R` chooses solutions of the local equation, then every weighted operator `ℛᶜ` satisfies RLL. -/
theorem weightedOp_satisfiesRLL (A : X → Matrix (Fin 2) (Fin 2) K) (R : Triple X → Triple X)
    (hR : ∀ q, LocalEquation A q (R q)) (c : Triple X → K) :
    SatisfiesRLL A (weightedOp R c) := by
  rw [satisfiesRLL_iff_coeff]
  intro q p
  rw [weightedOp_single, one_mul]
  by_cases hp : R q = p
  · subst hp
    have hloc : emb12 (A (R q).1) * emb13 (A (R q).2.1) * emb23 (A (R q).2.2) =
        emb23 (A q.2.2) * emb13 (A q.2.1) * emb12 (A q.1) := hR q
    simp [hloc]
  · simp [hp]

/-- **Proposition `prop:linearization`(i), converse under local uniqueness.**
Over an integral domain `K`, if the local outputs of `A` are uniquely given by `R`, then every
linear operator `T` satisfying RLL equals `weightedOp R c` with `c q = T (single q 1) (R q)`. -/
theorem eq_weightedOp_of_satisfiesRLL [IsDomain K] (A : X → Matrix (Fin 2) (Fin 2) K)
    (R : Triple X → Triple X) (huniq : ∀ q p, LocalEquation A q p → p = R q)
    (T : (Triple X →₀ K) →ₗ[K] (Triple X →₀ K)) (hT : SatisfiesRLL A T) :
    T = weightedOp R (fun q ↦ T (Finsupp.single q 1) (R q)) := by
  classical
  have hloc := (satisfiesRLL_iff_localEquation A T).mp hT
  refine Finsupp.lhom_ext' fun q ↦ LinearMap.ext_ring ?_
  change T (Finsupp.single q 1) = weightedOp R _ (Finsupp.single q 1)
  rw [weightedOp_single, one_mul]
  ext p
  by_cases hp : R q = p
  · subst hp
    exact Finsupp.single_eq_same.symm
  · rw [Finsupp.single_eq_of_ne (Ne.symm hp)]
    by_contra hne
    exact hp (huniq q p (hloc q p hne)).symm

/-- **Proposition `prop:linearization`(i), equivalence.**
Over an integral domain `K`, when `LocalEquation A q p ↔ p = R q`, a linear operator `T`
satisfies RLL if and only if `T = weightedOp R c` for some weighting `c : Triple X → K`. -/
theorem satisfiesRLL_iff_exists_weightedOp [IsDomain K] (A : X → Matrix (Fin 2) (Fin 2) K)
    (R : Triple X → Triple X) (hR : ∀ q p, LocalEquation A q p ↔ p = R q)
    (T : (Triple X →₀ K) →ₗ[K] (Triple X →₀ K)) :
    SatisfiesRLL A T ↔ ∃ c : Triple X → K, T = weightedOp R c := by
  constructor
  · intro hT
    exact ⟨fun q ↦ T (Finsupp.single q 1) (R q),
      eq_weightedOp_of_satisfiesRLL A R (fun q p h ↦ (hR q p).mp h) T hT⟩
  · rintro ⟨c, rfl⟩
    exact weightedOp_satisfiesRLL A R (fun q ↦ (hR q (R q)).mpr rfl) c

end RLL

section QuantumTE

variable {K X : Type*} [CommRing K]

/-- The quantum (linear) tetrahedron equation for the weighted operator `twistStep R c`. -/
def SatisfiesQuantumTE (R : Triple X → Triple X) (c : Triple X → K) : Prop :=
  twistStep R c 2 4 5 ∘ₗ twistStep R c 1 3 5 ∘ₗ twistStep R c 0 3 4 ∘ₗ twistStep R c 0 1 2 =
    twistStep R c 0 1 2 ∘ₗ twistStep R c 0 3 4 ∘ₗ twistStep R c 1 3 5 ∘ₗ twistStep R c 2 4 5

private theorem quantumTE_lhs_single (R : Triple X → Triple X) (c : Triple X → K) (s : State X) :
    (twistStep R c 2 4 5 ∘ₗ twistStep R c 1 3 5 ∘ₗ twistStep R c 0 3 4 ∘ₗ twistStep R c 0 1 2)
      (Finsupp.single s (1 : K)) =
      Finsupp.single (leftPath R s) (∏ n : Fin 4, c (leftInputs R s n)) := by
  simp only [LinearMap.comp_apply, twistStep_single, leftPath, leftInputs,
    Fin.prod_univ_four, Matrix.cons_val, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄]
  congr 1
  ring

private theorem quantumTE_rhs_single (R : Triple X → Triple X) (c : Triple X → K) (s : State X) :
    (twistStep R c 0 1 2 ∘ₗ twistStep R c 0 3 4 ∘ₗ twistStep R c 1 3 5 ∘ₗ twistStep R c 2 4 5)
      (Finsupp.single s (1 : K)) =
      Finsupp.single (rightPath R s) (∏ n : Fin 4, c (rightInputs R s n)) := by
  simp only [LinearMap.comp_apply, twistStep_single, rightPath, rightInputs,
    Fin.prod_univ_four, Matrix.cons_val, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄]
  congr 1
  ring

/-- **Proposition `prop:linearization`(ii), unweighted equivalence.**
Over any nontrivial commutative ring `K`, the unweighted permutation operator `ℛ = ℛ¹` satisfies
the quantum tetrahedron equation if and only if `R` satisfies the functional tetrahedron equation. -/
theorem untwisted_quantumTE_iff_isTetrahedronMap [Nontrivial K] (R : Triple X → Triple X) :
    SatisfiesQuantumTE (K := K) R (fun _ ↦ 1) ↔ IsTetrahedronMap R := by
  constructor
  · intro h s
    have hs := congrFun (congrArg DFunLike.coe h) (Finsupp.single s (1 : K))
    rw [quantumTE_lhs_single, quantumTE_rhs_single] at hs
    simp only [Finset.prod_const_one] at hs
    have heval := congrFun (congrArg DFunLike.coe hs) (leftPath R s)
    simp only [Finsupp.single_eq_same] at heval
    by_contra hne
    rw [Finsupp.single_eq_of_ne hne] at heval
    exact one_ne_zero heval
  · intro hR
    exact untwisted_tetrahedron R hR

/-- **Proposition `prop:linearization`(ii), exact weighted characterization.**
Over an integral domain `K` and for any everywhere-nonzero weighting `c : Triple X → K`,
`ℛᶜ` satisfies the quantum tetrahedron equation if and only if `R` satisfies the functional
tetrahedron equation and `c` is a tetrahedral cocycle. -/
theorem weighted_quantumTE_iff_isTetrahedronMap_and_cocycle [IsDomain K]
    (R : Triple X → Triple X) (c : Triple X → K) (hc : ∀ q, c q ≠ 0) :
    SatisfiesQuantumTE R c ↔ IsTetrahedronMap R ∧ IsTetraCocycle R c := by
  constructor
  · intro h
    have hpath : IsTetrahedronMap R := by
      intro s
      have hs := congrFun (congrArg DFunLike.coe h) (Finsupp.single s (1 : K))
      rw [quantumTE_lhs_single, quantumTE_rhs_single] at hs
      have hprod_ne : (∏ n : Fin 4, c (leftInputs R s n)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun n _ ↦ hc _
      have heval := congrFun (congrArg DFunLike.coe hs) (leftPath R s)
      simp only [Finsupp.single_eq_same] at heval
      by_contra hne
      rw [Finsupp.single_eq_of_ne hne] at heval
      exact hprod_ne heval
    refine ⟨hpath, fun s ↦ ?_⟩
    have hs := congrFun (congrArg DFunLike.coe h) (Finsupp.single s (1 : K))
    rw [quantumTE_lhs_single, quantumTE_rhs_single, hpath s] at hs
    have heval := congrFun (congrArg DFunLike.coe hs) (rightPath R s)
    simpa only [Finsupp.single_eq_same] using heval
  · rintro ⟨hR, hc_coc⟩
    exact twist_tetrahedron R hR c hc_coc

/-- **Proposition `prop:linearization`(ii), weighting obstruction.**
Over an integral domain `K`, if `R` fails the functional tetrahedron equation, then EVERY
everywhere-nonzero weighting `c` also fails the quantum tetrahedron equation. -/
theorem not_weighted_quantumTE_of_not_isTetrahedronMap [IsDomain K]
    (R : Triple X → Triple X) (hfail : ¬ IsTetrahedronMap R)
    (c : Triple X → K) (hc : ∀ q, c q ≠ 0) :
    ¬ SatisfiesQuantumTE R c := by
  intro hq
  exact hfail ((weighted_quantumTE_iff_isTetrahedronMap_and_cocycle R c hc).mp hq).1

end QuantumTE

section FiniteCounterexample

/-- **Quantum RLL counterexample over `F₄` (and any field `K` receiving a ring hom from `F₄`).**
There is a 12-element set `S` of invertible upper-triangular `2 × 2` matrices over `F₄` and a
local map `R : Triple S → Triple S` such that, after mapping entries along `ι : F₄ →+* K`:
1. Every weighted operator `ℛᶜ` satisfies the RLL relation, and conversely every RLL operator
   has the form `ℛᶜ`.
2. For every everywhere-nonzero weighting `c : Triple S → K`, `ℛᶜ` fails the quantum tetrahedron
   equation (and `ℛ¹` fails over every nontrivial commutative ring). -/
theorem exists_rll_counterexample_galoisField_four {K : Type*} [Field K]
    (ι : GaloisField 2 2 →+* K) :
    ∃ (S : Set (Matrix (Fin 2) (Fin 2) (GaloisField 2 2))) (R : Triple S → Triple S),
      Nat.card S = 12 ∧
      (∀ M ∈ S, M.det ≠ 0) ∧
      (∀ T : (Triple S →₀ K) →ₗ[K] (Triple S →₀ K),
        SatisfiesRLL (fun x : S ↦ x.1.map ι) T ↔ ∃ c, T = weightedOp R c) ∧
      (∀ c : Triple S → K, (∀ q, c q ≠ 0) → ¬ SatisfiesQuantumTE R c) := by
  obtain ⟨S, hcard, hdet, -, R, hloc, hfail⟩ := TGL2Finite.exists_twelve_matrices_galoisField_four
  have hlocK : ∀ q q' : Triple S, LocalEquation (fun x : S ↦ x.1.map ι) q q' ↔ q' = R q := by
    intro q q'
    rw [← hloc q q']
    have hmap : ∀ (M₁ M₂ M₃ : Matrix (Fin 2) (Fin 2) (GaloisField 2 2)),
        emb12 (M₁.map ι) * emb13 (M₂.map ι) * emb23 (M₃.map ι) =
          (emb12 M₁ * emb13 M₂ * emb23 M₃).map ι := by
      intro M₁ M₂ M₃
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_three]
    have hmapR : ∀ (M₁ M₂ M₃ : Matrix (Fin 2) (Fin 2) (GaloisField 2 2)),
        emb23 (M₃.map ι) * emb13 (M₂.map ι) * emb12 (M₁.map ι) =
          (emb23 M₃ * emb13 M₂ * emb12 M₁).map ι := by
      intro M₁ M₂ M₃
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_three]
    unfold LocalEquation
    rw [hmap, hmapR]
    constructor
    · intro h
      ext i j
      exact ι.injective (congrFun (congrFun h i) j)
    · intro h
      rw [h]
  refine ⟨S, R, hcard, hdet, ?_, ?_⟩
  · intro T
    exact satisfiesRLL_iff_exists_weightedOp (fun x : S ↦ x.1.map ι) R hlocK T
  · intro c hc
    exact not_weighted_quantumTE_of_not_isTetrahedronMap R hfail c hc

end FiniteCounterexample

end IntegrableSystems.Simplex.TetrahedronLinearization
