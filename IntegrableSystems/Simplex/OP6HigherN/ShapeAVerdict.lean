module

public import IntegrableSystems.Simplex.SGaugeN4.ZeroPatternClassification
public import IntegrableSystems.Simplex.SGaugeN4.ShapeAStructure
public import IntegrableSystems.Simplex.OP6HigherN.ShapeAArbitraryDeg
public import IntegrableSystems.Simplex.OP6HigherN.ShapeACocycle
public import IntegrableSystems.Simplex.OP6HigherN.ShapeABaseInertness
public import IntegrableSystems.Simplex.OP6HigherN.ShapeAFibreNoGo
public import IntegrableSystems.Simplex.OP6HigherN.ShapeARationalWitness

/-!
# The Shared `ShapeA` Verdict at `N = 4` (Open Problem 6 Capstone)

This module synthesizes the complete structural verdict on shared two-sided birational
`3 × 3` local Lax families at `N = 4` (Section 7 of the tetrahedron-refactorization paper):

1. **Zero-pattern reduction (`ZeroPatternClassification.classify_two_sided_zero_pattern`):**
   Over any infinite field `K`, every generically invertible two-sided polynomial `3 × 3` family
   `A` is `IsConstPoly A ∨ IsShapeAPoly A ∨ IsShapeA'Poly A`, and `antiTranspose` swaps
   `ShapeA ↔ ShapeA'` while preserving `LocalEquation4` (`localEquation4_antiTranspose_iff`).

2. **Exact block decomposition (`ShapeAStructure.shapeA_localEquation4_iff`):**
   Every `ShapeA` family `L = (B, e)` splits `LocalEquation4` into the `3 × 3` local Yang–Baxter
   equation `LocalEquation B (x, y, z) (u, v, w)` together with the `T_LR`-scaling law
   `B(r) = diag(e(u)⁻¹, e(v)⁻¹) * B(t) * diag(e(x), e(y))` and `e(w) * e(r) = e(z) * e(t)`.

3. **Pillar 1 — Exact Conserved-`e` Cocycle Equivalence (`ShapeACocycle`):**
   Over **any** field `K`, whenever `e` is conserved on all four slots (`e u = e x`, `e v = e y`,
   `e w = e z`, `e r = e t`) and `R_B` is cocycle-equivariant under a commutative group action
   (such as diagonal conjugation `conjDiag`), the functional 4-simplex equation for the `ShapeA`
   lift holds **if and only if** the tetrahedron equation for `R_B` holds on `baseState s`
   (`conservedE_fourSimplex_iff_tetrahedron`, `conservedE_fourSimplex_iff_tetrahedron_field`).
   In particular, every conserved-`a` lower-triangular lift `[[a, 0, 0], [c, g(a), 0], [0, 0, h(a)]]`
   for arbitrary functions `g, h : K → K` automatically satisfies the 4-simplex equation
   (`lowerTriLift_fourSimplex`).

4. **Pillar 2 — Complete Inertness of Failing Birational `2 × 2` Bases (`ShapeABaseInertness`):**
   Over **any** infinite field `K`, every failing birational `2 × 2` base family is `T_LR`-rigid
   and therefore forces `e` to be constant (making the 4th slot strictly inert, `B(r) = B(t)`):
   - All arbitrary-degree Class `B₄` cones (`shapeA_classB4_forces_const_e`),
   - All arbitrary-degree Class `B₁` three-folds (`shapeA_classB1_forces_const_e`),
   - All 8 birational hyperplane surface polytopes (`d0`: `T, -T, D₂, D₃`; `b0`: `B₁, B₂, B₃, B₄`)
     and their `conjJ2` / `transpose` images (`a0`, `c0`) via `shapeA_birational_base_forces_const_e`.

5. **Pillar 3 — Complete No-Go / Decoupling for Positive-Dimensional Local `B`-Fibre Families
   (`ShapeAArbitraryDeg` + `ShapeAFibreNoGo`):**
   - All 5 ambient 3-dim-fibre groups (`GL₂`, Lower Borel `B₂ᵀ`, Upper Borel `B₂`, Full Diagonal,
     Full Antidiagonal): no polynomial `e` gives generically unique outputs over any algebraically
     closed field `K` (`gl2Full_poly_not_generically_unique`, `lowerBorel_poly_not_generically_unique`,
     `upperBorel_poly_not_generically_unique`, `diagFull_poly_not_generically_unique`,
     `antiDiagFull_poly_not_generically_unique`).
   - All `a = 1` and `ShapeA'` `d = 1` polynomial families: `a1LowerTri`, `a1UpperTri`, `a1Full`,
     `shapeA'D1LowerTri`, `shapeA'D1Full` (`a1LowerTri_poly_not_birational`,
     `a1UpperTri_poly_not_birational`, `a1Full_poly_not_generically_unique`,
     `shapeA'_d1LowerTri_poly_not_birational`, `shapeA'_d1Full_poly_not_generically_unique`).
   - All `t`-independent 1-dim-fibre constraint classes (`d1LowerTri`, `SL₂`, `{det B = a}`,
     `{det B = d}`): exact determinant identities (`sl2Full_det_eq_one_iff`, `detEqA_iff`,
     `detEqD_iff`), monomial/single-weight involutions (`sl2LowerTri_monomial_not_unique`,
     `sl2Full_weight_m0_not_unique`), and the Integral-Domain Decoupling Theorem
     (`decoupled_of_finite_candidates_and_unique`, `d1LowerTri_decoupled_of_unique`) showing
     zero backward coupling `t → (u, v, w)` — sharp because conserved-`e` lifts (e.g. `e = a`
     on `d1LowerTri` / `{det B = a}`, `e = det B` on `d1Full`, `e = a + 1` on `SL₂`) DO exist
     and satisfy the 4-simplex equation by Pillar 1!
   - All monomial antidiagonal curves `[[0, t, 0], [t^k, 0, 0], [0, 0, t^m]]` (`k, m : ℤ`) over
     any infinite field with `2 ≠ 0` (`monomial_antidiag_not_generically_unique`).

6. **Pillar 4 — Sharp Rational Boundary Witness (`ShapeARationalWitness`):**
   Over any `CharZero` field `K`, the degree-`-1` rational family
   `A(c, d) = [[1, 0, 0], [c, d, 0], [0, 0, (c + d)⁻¹]]` achieves:
   - Exact generic forward uniqueness (`local_iff`, `localMapRat_regular`),
   - Genuine bidirectional 4-label coupling (`genuine_four_label_coupling`),
   - Exact failure of two-sided birationality via an explicit 2-input witness
     (`two_distinct_inputs_witness`), and
   - Explicit 4-simplex failure (`witnessState_pathsRegular`, `fourSimplex_fails`).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.OP6HigherN.ShapeAVerdict

open Matrix MvPolynomial
open IntegrableSystems.Simplex
open IntegrableSystems.Simplex.GaugeFourSimplex (LocalEquation4)
open IntegrableSystems.Simplex.TGL2Algebraic (Generically)
open IntegrableSystems.Simplex.SGaugeN4.ZeroPatternClassification
open IntegrableSystems.Simplex.OP6HigherN.ShapeAArbitraryDeg
open IntegrableSystems.Simplex.OP6HigherN.ShapeACocycle
open IntegrableSystems.Simplex.OP6HigherN.ShapeABaseInertness
open IntegrableSystems.Simplex.OP6HigherN.ShapeAFibreNoGo
open IntegrableSystems.Simplex.OP6HigherN.ShapeARationalWitness
open IntegrableSystems.Simplex.ThreeFold.ClassB4Arb (OnB4)
open IntegrableSystems.Simplex.ThreeFold.ClassB1Arb (OnB1)

/-- **Pillar 1 Capstone (Conserved-`e` Cocycle Equivalence):**
for any commutative group action `G` on `X` and conserved-`e` cocycle-equivariant base map `R_B`,
the functional 4-simplex equation for the `ShapeA` lift is strictly equivalent to the tetrahedron
equation for `R_B`, and every conserved-`a` lower-triangular family
`[[a, 0, 0], [c, g(a), 0], [0, 0, h(a)]]` satisfies the 4-simplex equation automatically. -/
theorem pillar1_conservedE_cocycle_verdict {K : Type*} [Field K] :
    (∀ {X G : Type*} [CommGroup G] [MulAction G X] {R_B : Triple X → Triple X} {e : X → G}
      (_hC : ConservedECocycle R_B e) (s : FourSimplex.State X),
        FourSimplex.leftPath (shapeALift R_B e) s = FourSimplex.rightPath (shapeALift R_B e) s ↔
          RefactorizationPrinciple.leftPath R_B (baseState s) =
            RefactorizationPrinciple.rightPath R_B (baseState s)) ∧
    (∀ (g h : K → K) (s : FourSimplex.State (K × K)),
      (∀ i : Fin 10, (s i).1 ≠ 0) →
      (∀ i : Fin 10, g (s i).1 ≠ 0) →
      (∀ i : Fin 10, h (s i).1 ≠ 0) →
      FourSimplex.leftPath (lowerTriLift g h) s = FourSimplex.rightPath (lowerTriLift g h) s) :=
  ⟨fun hC s ↦ conservedE_fourSimplex_iff_tetrahedron hC s,
   fun g h s ha hg hh ↦ lowerTriLift_fourSimplex g h s ha hg hh⟩

/-- **Pillar 2 Capstone (Complete `T_LR`-Rigidity & Inertness of Failing Birational Bases):**
over any infinite field `K`, arbitrary-degree Class `B₄` cones, arbitrary-degree Class `B₁`
three-folds, and all 8 birational hyperplane surface polytopes (`T, -T, D₂, D₃, B₁, B₂, B₃, B₄`)
are `T_LR`-rigid (`ex = ey ∧ eu = ev`), forcing `e` constant (hence `B(r) = B(t)`) in every
`ShapeA` lift via `shapeA_birational_base_forces_const_e`. -/
theorem pillar2_birational_base_inertness_verdict {K : Type*} [Field K] [Infinite K] :
    (∀ (F₁ F₂ F₃ : RatFunc K), F₁ ≠ 0 → F₂ ≠ 0 → F₃ ≠ 0 →
      ∀ ex ey eu ev : K, ex ≠ 0 → ey ≠ 0 → eu ≠ 0 → ev ≠ 0 →
        (∀ M, OnB4 (RingHom.id K) F₁ F₂ F₃ M →
          OnB4 (RingHom.id K) F₁ F₂ F₃ (tlrScale ex ey eu ev M)) →
        ex = ey ∧ eu = ev) ∧
    (∀ (F₀ F₁ F₂ F₃ : RatFunc K), F₀ ≠ 0 → F₁ ≠ 0 → F₂ ≠ 0 → F₃ ≠ 0 →
      ∀ ex ey eu ev : K, ex ≠ 0 → ey ≠ 0 → eu ≠ 0 → ev ≠ 0 →
        (∀ M, OnB1 (RingHom.id K) F₀ F₁ F₂ F₃ M →
          OnB1 (RingHom.id K) F₀ F₁ F₂ F₃ (tlrScale ex ey eu ev M)) →
        ex = ey ∧ eu = ev) ∧
    (∀ {c₁ c₂ c₃ : K}, c₁ ≠ 0 → c₂ ≠ 0 → c₃ ≠ 0 →
      ∀ ex ey eu ev : K, ex ≠ 0 → ey ≠ 0 → eu ≠ 0 → ev ≠ 0 →
        (∀ M, OnD0 (fun a b c ↦ c₁ * a + c₂ * b + c₃ * c = 0) M →
          OnD0 (fun a b c ↦ c₁ * a + c₂ * b + c₃ * c = 0) (tlrScale ex ey eu ev M)) →
        ex = ey ∧ eu = ev) ∧
    (∀ {c₁ c₂ c₃ : K}, c₁ ≠ 0 → c₂ ≠ 0 → c₃ ≠ 0 →
      ∀ ex ey eu ev : K, ex ≠ 0 → ey ≠ 0 → eu ≠ 0 → ev ≠ 0 →
        (∀ M, OnD0 (fun a b c ↦ c₁ * b * c + c₂ * a * c + c₃ * a * b = 0) M →
          OnD0 (fun a b c ↦ c₁ * b * c + c₂ * a * c + c₃ * a * b = 0) (tlrScale ex ey eu ev M)) →
        ex = ey ∧ eu = ev) ∧
    (∀ {c₁ c₂ c₃ c₄ : K}, c₁ ≠ 0 → c₂ ≠ 0 → c₃ ≠ 0 → c₄ ≠ 0 →
      ∀ ex ey eu ev : K, ex ≠ 0 → ey ≠ 0 → eu ≠ 0 → ev ≠ 0 →
        (∀ M, OnD0 (fun a b c ↦ c₁ * c + c₂ * b * c + c₃ * a + c₄ * a * c = 0) M →
          OnD0 (fun a b c ↦ c₁ * c + c₂ * b * c + c₃ * a + c₄ * a * c = 0)
            (tlrScale ex ey eu ev M)) →
        ex = ey ∧ eu = ev) ∧
    (∀ {c₁ c₂ c₃ c₄ : K}, c₁ ≠ 0 → c₂ ≠ 0 → c₃ ≠ 0 → c₄ ≠ 0 →
      ∀ ex ey eu ev : K, ex ≠ 0 → ey ≠ 0 → eu ≠ 0 → ev ≠ 0 →
        (∀ M, OnD0 (fun a b c ↦ c₁ * b + c₂ * b * c + c₃ * a + c₄ * a * b = 0) M →
          OnD0 (fun a b c ↦ c₁ * b + c₂ * b * c + c₃ * a + c₄ * a * b = 0)
            (tlrScale ex ey eu ev M)) →
        ex = ey ∧ eu = ev) ∧
    (∀ {c₁ c₂ c₃ c₄ : K}, c₁ ≠ 0 → c₂ ≠ 0 → c₃ ≠ 0 → c₄ ≠ 0 →
      ∀ ex ey eu ev : K, ex ≠ 0 → ey ≠ 0 → eu ≠ 0 → ev ≠ 0 →
        (∀ M, OnB0 (fun a c d ↦ c₁ * d + c₂ * c + c₃ * c * d + c₄ * a * d = 0) M →
          OnB0 (fun a c d ↦ c₁ * d + c₂ * c + c₃ * c * d + c₄ * a * d = 0)
            (tlrScale ex ey eu ev M)) →
        ex = ey ∧ eu = ev) ∧
    (∀ {c₁ c₂ c₃ c₄ : K}, c₁ ≠ 0 → c₂ ≠ 0 → c₃ ≠ 0 → c₄ ≠ 0 →
      ∀ ex ey eu ev : K, ex ≠ 0 → ey ≠ 0 → eu ≠ 0 → ev ≠ 0 →
        (∀ M, OnB0 (fun a c d ↦ c₁ * c + c₂ * a + c₃ * a * d + c₄ * a * c = 0) M →
          OnB0 (fun a c d ↦ c₁ * c + c₂ * a + c₃ * a * d + c₄ * a * c = 0)
            (tlrScale ex ey eu ev M)) →
        ex = ey ∧ eu = ev) ∧
    (∀ {c₁ c₂ c₃ : K}, c₁ ≠ 0 → c₂ ≠ 0 → c₃ ≠ 0 →
      ∀ ex ey eu ev : K, ex ≠ 0 → ey ≠ 0 → eu ≠ 0 → ev ≠ 0 →
        (∀ M, OnB0 (fun a c d ↦ c₁ * c * d + c₂ * c * c + c₃ * a * d = 0) M →
          OnB0 (fun a c d ↦ c₁ * c * d + c₂ * c * c + c₃ * a * d = 0)
            (tlrScale ex ey eu ev M)) →
        ex = ey ∧ eu = ev) ∧
    (∀ {c₁ c₂ c₃ : K}, c₁ ≠ 0 → c₂ ≠ 0 → c₃ ≠ 0 →
      ∀ ex ey eu ev : K, ex ≠ 0 → ey ≠ 0 → eu ≠ 0 → ev ≠ 0 →
        (∀ M, OnB0 (fun a c d ↦ c₁ * c * c + c₂ * a * d + c₃ * a * c = 0) M →
          OnB0 (fun a c d ↦ c₁ * c * c + c₂ * a * d + c₃ * a * c = 0)
            (tlrScale ex ey eu ev M)) →
        ex = ey ∧ eu = ev) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F₁ F₂ F₃ h1 h2 h3 ex ey eu ev hx hy hu hv h
    exact classB4_tlr_forces_eq F₁ F₂ F₃ h1 h2 h3 hx hy hu hv h
  · intro F₀ F₁ F₂ F₃ h0 h1 h2 h3 ex ey eu ev hx hy hu hv h
    obtain ⟨hxy, hux, hvx⟩ := classB1_tlr_forces_eq F₀ F₁ F₂ F₃ h0 h1 h2 h3 hx hy hu hv h
    exact ⟨hxy, hux.trans hvx.symm⟩
  · intro c₁ c₂ c₃ h1 h2 h3 ex ey eu ev hx _ hu hv h
    exact d0_T_tlr_forces_eq h1 h2 h3 hx hu hv h
  · intro c₁ c₂ c₃ h1 h2 h3 ex ey eu ev hx hy hu hv h
    exact d0_negT_tlr_forces_eq h1 h2 h3 hx hy hu hv h
  · intro c₁ c₂ c₃ c₄ h1 h2 h3 h4 ex ey eu ev hx _ hu hv h
    obtain ⟨hxy, hux, hvx⟩ := d0_D2_tlr_forces_eq h1 h2 h3 h4 hx hu hv h
    exact ⟨hxy, hux.trans hvx.symm⟩
  · intro c₁ c₂ c₃ c₄ h1 h2 h3 h4 ex ey eu ev hx hy hu hv h
    obtain ⟨hxy, hux, hvx⟩ := d0_D3_tlr_forces_eq h1 h2 h3 h4 hx hy hu hv h
    exact ⟨hxy, hux.trans hvx.symm⟩
  · intro c₁ c₂ c₃ c₄ h1 h2 h3 h4 ex ey eu ev hx hy hu hv h
    obtain ⟨hxy, hux, hvx⟩ := b0_B1_tlr_forces_eq h1 h2 h3 h4 hx hy hu hv h
    exact ⟨hxy, hux.trans hvx.symm⟩
  · intro c₁ c₂ c₃ c₄ h1 h2 h3 h4 ex ey eu ev hx _ hu hv h
    obtain ⟨hxy, hux, hvx⟩ := b0_B2_tlr_forces_eq h1 h2 h3 h4 hx hu hv h
    exact ⟨hxy, hux.trans hvx.symm⟩
  · intro c₁ c₂ c₃ h1 h2 h3 ex ey eu ev hx hy hu hv h
    exact b0_B3_tlr_forces_eq h1 h2 h3 hx hy hu hv h
  · intro c₁ c₂ c₃ h1 h2 h3 ex ey eu ev hx hy hu hv h
    exact b0_B4_tlr_forces_eq h1 h2 h3 hx hy hu hv h

/-- **Pillar 3 Capstone (Positive-Dimensional Local `B`-Fibre No-Go Verdict):**
over any algebraically closed `CharZero` field `K`:
- All 5 ambient 3-dim-fibre groups (`GL₂`, Lower Borel, Upper Borel, Diagonal, Antidiagonal)
  have no polynomial `e` with generically unique outputs;
- All `a = 1` / `ShapeA'` `d = 1` polynomial families (`a1LowerTri`, `a1UpperTri`, `a1Full`,
  `shapeA'D1LowerTri`, `shapeA'D1Full`) fail two-sided birationality / generic uniqueness;
- All monomial antidiagonal curves `[[0, t, 0], [t^k, 0, 0], [0, 0, t^m]]` fail generic uniqueness. -/
theorem pillar3_positive_dim_fibre_nogo_verdict {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] :
    (∀ (e : MvPolynomial (Fin 4) K) (R : Quadruple (Fin 4 → K) → Quadruple (Fin 4 → K)),
      ¬ Generically fun x : Fin 4 × Fin 4 → K ↦
        ∀ q' : Quadruple (Fin 4 → K),
          LocalEquation4 (fun p ↦ mkShapeA !![p 0, p 1; p 2, p 3] (eval p e))
            (fun i ↦ x (0, i), fun i ↦ x (1, i), fun i ↦ x (2, i), fun i ↦ x (3, i)) q' ↔
            q' = R (fun i ↦ x (0, i), fun i ↦ x (1, i), fun i ↦ x (2, i), fun i ↦ x (3, i))) ∧
    (∀ (e : MvPolynomial (Fin 3) K) (R : Quadruple (Fin 3 → K) → Quadruple (Fin 3 → K)),
      ¬ Generically fun x : Fin 4 × Fin 3 → K ↦
        ∀ q' : Quadruple (Fin 3 → K),
          LocalEquation4 (fun p ↦ mkShapeA !![p 0, 0; p 1, p 2] (eval p e))
            (fun i ↦ x (0, i), fun i ↦ x (1, i), fun i ↦ x (2, i), fun i ↦ x (3, i)) q' ↔
            q' = R (fun i ↦ x (0, i), fun i ↦ x (1, i), fun i ↦ x (2, i), fun i ↦ x (3, i))) ∧
    (∀ (e : MvPolynomial (Fin 3) K) (R : Quadruple (Fin 3 → K) → Quadruple (Fin 3 → K)),
      ¬ Generically fun x : Fin 4 × Fin 3 → K ↦
        ∀ q' : Quadruple (Fin 3 → K),
          LocalEquation4 (fun p ↦ mkShapeA !![p 0, p 1; 0, p 2] (eval p e))
            (fun i ↦ x (0, i), fun i ↦ x (1, i), fun i ↦ x (2, i), fun i ↦ x (3, i)) q' ↔
            q' = R (fun i ↦ x (0, i), fun i ↦ x (1, i), fun i ↦ x (2, i), fun i ↦ x (3, i))) ∧
    (∀ (e : MvPolynomial (Fin 2) K) (R : Quadruple (Fin 2 → K) → Quadruple (Fin 2 → K)),
      ¬ Generically fun x : Fin 4 × Fin 2 → K ↦
        ∀ q' : Quadruple (Fin 2 → K),
          LocalEquation4 (fun p ↦ mkShapeA !![p 0, 0; 0, p 1] (eval p e))
            (fun i ↦ x (0, i), fun i ↦ x (1, i), fun i ↦ x (2, i), fun i ↦ x (3, i)) q' ↔
            q' = R (fun i ↦ x (0, i), fun i ↦ x (1, i), fun i ↦ x (2, i), fun i ↦ x (3, i))) ∧
    (∀ (e : MvPolynomial (Fin 2) K) (R : Quadruple (Fin 2 → K) → Quadruple (Fin 2 → K)),
      ¬ Generically fun x : Fin 4 × Fin 2 → K ↦
        ∀ q' : Quadruple (Fin 2 → K),
          LocalEquation4 (fun p ↦ mkShapeA !![0, p 0; p 1, 0] (eval p e))
            (fun i ↦ x (0, i), fun i ↦ x (1, i), fun i ↦ x (2, i), fun i ↦ x (3, i)) q' ↔
            q' = R (fun i ↦ x (0, i), fun i ↦ x (1, i), fun i ↦ x (2, i), fun i ↦ x (3, i))) ∧
    (∀ (e : MvPolynomial (Fin 2) K) (R R' : Quadruple (K × K) → Quadruple (K × K)),
      (Generically fun x : Fin 4 × Fin 2 → K ↦
        ∀ q' : Quadruple (K × K),
          LocalEquation4 (a1UpperTriBlock (eval2 e))
            ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1))) q' ↔
            q' = R ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1)))) →
      (Generically fun x : Fin 4 × Fin 2 → K ↦
        ∀ q : Quadruple (K × K),
          LocalEquation4 (a1UpperTriBlock (eval2 e)) q
            ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1))) ↔
            q = R' ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1)))) →
      False) ∧
    (∀ (e : MvPolynomial (Fin 2) K) (R R' : Quadruple (K × K) → Quadruple (K × K)),
      (Generically fun x : Fin 4 × Fin 2 → K ↦
        ∀ q' : Quadruple (K × K),
          LocalEquation4 (shapeA'D1LowerTriBlock (eval2 e))
            ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1))) q' ↔
            q' = R ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1)))) →
      (Generically fun x : Fin 4 × Fin 2 → K ↦
        ∀ q : Quadruple (K × K),
          LocalEquation4 (shapeA'D1LowerTriBlock (eval2 e)) q
            ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1))) ↔
            q = R' ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1)))) →
      False) ∧
    (∀ (e : MvPolynomial (Fin 3) K) (R : Quadruple (K × K × K) → Quadruple (K × K × K)),
      ¬ Generically fun x : Fin 4 × Fin 3 → K ↦
        ∀ q' : Quadruple (K × K × K),
          LocalEquation4 (shapeA'D1FullBlock e)
            ((x (0, 0), x (0, 1), x (0, 2)), (x (1, 0), x (1, 1), x (1, 2)),
             (x (2, 0), x (2, 1), x (2, 2)), (x (3, 0), x (3, 1), x (3, 2))) q' ↔
            q' = R ((x (0, 0), x (0, 1), x (0, 2)), (x (1, 0), x (1, 1), x (1, 2)),
              (x (2, 0), x (2, 1), x (2, 2)), (x (3, 0), x (3, 1), x (3, 2)))) ∧
    (∀ (k m : ℤ) (R : Quadruple K → Quadruple K),
      ¬ Generically fun x : Fin 4 → K ↦
        (R (x 0, x 1, x 2, x 3)).1 ≠ 0 ∧ (R (x 0, x 1, x 2, x 3)).2.1 ≠ 0 ∧
        (R (x 0, x 1, x 2, x 3)).2.2.1 ≠ 0 ∧ (R (x 0, x 1, x 2, x 3)).2.2.2 ≠ 0 ∧
        ∀ q' : Quadruple K,
          q'.1 ≠ 0 → q'.2.1 ≠ 0 → q'.2.2.1 ≠ 0 → q'.2.2.2 ≠ 0 →
          (LocalEquation4 (monoAntiBlock k m) (x 0, x 1, x 2, x 3) q' ↔
            q' = R (x 0, x 1, x 2, x 3))) :=
  ⟨gl2Full_poly_not_generically_unique,
   lowerBorel_poly_not_generically_unique,
   upperBorel_poly_not_generically_unique,
   diagFull_poly_not_generically_unique,
   antiDiagFull_poly_not_generically_unique,
   fun e R R' h1 h2 ↦ a1UpperTri_poly_not_birational e R R' h1 h2,
   fun e R R' h1 h2 ↦ shapeA'_d1LowerTri_poly_not_birational e R R' h1 h2,
   shapeA'_d1Full_poly_not_generically_unique,
   monomial_antidiag_not_generically_unique (by norm_num)⟩

/-- **Pillar 4 Capstone (Sharp Rational Boundary Witness `e(c, d) = (c + d)⁻¹`):**
over any `CharZero` field `K`, `A(c, d) = [[1, 0, 0], [c, d, 0], [0, 0, (c + d)⁻¹]]` achieves:
1. Exact generic forward uniqueness on `Domain`,
2. Genuine bidirectional 4-label coupling,
3. Failure of reverse uniqueness (2 distinct regular inputs mapping to the same regular output),
4. Failure of the 4-simplex equation on a regular 10-state where all 10 local calls stay in `Domain`. -/
theorem pillar4_rational_boundary_witness_verdict {K : Type*} [Field K] [CharZero K] :
    (∀ q : Quadruple (K × K), Domain q → ∀ q' : Quadruple (K × K),
      (q'.1.1 + q'.1.2 ≠ 0 ∧ q'.2.1.1 + q'.2.1.2 ≠ 0 ∧
       q'.2.2.1.1 + q'.2.2.1.2 ≠ 0 ∧ q'.2.2.2.1 + q'.2.2.2.2 ≠ 0) →
      (LocalEquation4 ratBlock q q' ↔ q' = localMapRat q)) ∧
    (∃ (q₁ q₂ : Quadruple (K × K)),
      Domain q₁ ∧ Domain q₂ ∧
      q₁.1 = q₂.1 ∧ q₁.2.1 = q₂.2.1 ∧ q₁.2.2.1 = q₂.2.2.1 ∧
      (localMapRat q₁).2.1 ≠ (localMapRat q₂).2.1 ∧
      (localMapRat q₁).2.2.1 ≠ (localMapRat q₂).2.2.1) ∧
    (∃ (q₁ q₂ qOut : Quadruple (K × K)),
      q₁ ≠ q₂ ∧ Domain q₁ ∧ Domain q₂ ∧
      LocalEquation4 ratBlock q₁ qOut ∧
      LocalEquation4 ratBlock q₂ qOut) ∧
    (FourSimplex.PathsRegular (localMapRat (K := K)) Domain (witnessState K) ∧
      FourSimplex.leftPath (localMapRat (K := K)) (witnessState K) ≠
        FourSimplex.rightPath (localMapRat (K := K)) (witnessState K)) := by
  refine ⟨fun q hq q' hq' ↦ local_iff q hq q' hq', ?_, ?_,
    ⟨witnessState_pathsRegular, fourSimplex_fails⟩⟩
  · obtain ⟨h0, h1, _, _, _, h2, h3, _, _, _⟩ := genuine_four_label_coupling (K := K)
    exact ⟨_, _, h0, h1, rfl, rfl, rfl, h2, h3⟩
  · obtain ⟨hne, hd1, hd2, hloc1, hloc2, _, _⟩ := two_distinct_inputs_witness (K := K)
    exact ⟨_, _, _, hne, hd1, hd2, hloc1, hloc2⟩

end IntegrableSystems.Simplex.OP6HigherN.ShapeAVerdict
