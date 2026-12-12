module

public import IntegrableSystems.Simplex.TetrahedronQuotient4D
public import IntegrableSystems.Simplex.TetrahedronPolytopes
public import Mathlib.Algebra.Polynomial.Laurent

/-!
# The real mixed-volume classification of the GL₂ character quotient

The six character images are literally the b0 images of the real projection.
All volumes below are the product-Lebesgue polarization already used by the
three-dimensional classification. No invariance principle is postulated.

The four-dimensional lattice-polytope convention requires nonempty support.
The imported three-dimensional convention also permits the empty polytope.
The simultaneous unit locus needs no additional dimension hypothesis.
-/

@[expose] public section

noncomputable section
open scoped Pointwise

namespace IntegrableSystems.Simplex.TetrahedronQuotient4DPolytopes

open TetrahedronPolytopes TetrahedronQuotient4D

abbrev R4 := Fin 4 → ℝ

/-- Coordinatewise inclusion of the four-dimensional integer lattice. -/
def embed4 (x : L4) : R4 := fun i => x i

/-- The real Newton polytope of an integral finite support. -/
def hull4 (A : Finset L4) : Set R4 := convexHull ℝ (embed4 '' (A : Set L4))

/-- A nonempty convex hull of finitely many integral points in four dimensions. -/
def IsLatticePolytope4 (N : Set R4) : Prop :=
  ∃ A : Finset L4, A.Nonempty ∧ N = hull4 A

/-- Real extension of the split lattice quotient `(i+j,k-j,l+j)`. -/
def πbR : R4 →ₗ[ℝ] R3 where
  toFun x := ![x 0 + x 1, x 2 - x 1, x 3 + x 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by ext i; fin_cases i <;> simp <;> ring

theorem piBR_embed4 (x : L4) : πbR (embed4 x) = embed (piB x) := by
  ext i
  fin_cases i <;> simp [πbR, embed4, embed, piB]

theorem piBR_hull4 (A : Finset L4) : πbR '' hull4 A = hull (A.image piB) := by
  unfold hull4 hull
  rw [LinearMap.image_convexHull, Finset.coe_image, Set.image_image, Set.image_image]
  exact congrArg (fun f : L4 → R3 => convexHull ℝ (f '' (A : Set L4)))
    (funext piBR_embed4)

theorem projection_isLatticePolytope {N : Set R4} (hN : IsLatticePolytope4 N) :
    IsLatticePolytope (πbR '' N) := by
  obtain ⟨A, _, rfl⟩ := hN
  exact ⟨A.image piB, piBR_hull4 A⟩

/-- The real row action of each of the six recorded 4 × 3 GL₂ matrices. -/
def characterGLR (m : Mode) : R4 →ₗ[ℝ] R3 where
  toFun x := Matrix.vecMul x ((characterGL m).map (Int.castRingHom ℝ))
  map_add' x y := Matrix.add_vecMul _ x y
  map_smul' a x := Matrix.smul_vecMul a x _

/-- The real row action of the corresponding b0 matrix. -/
def characterB0R (m : Mode) : R3 →ₗ[ℝ] R3 := realRowImage (characterB0 m)

/-- Strict factorization as real linear maps, for all six slots. -/
theorem characterGLR_factorization (m : Mode) :
    characterGLR m = (characterB0R m).comp πbR := by
  ext x i
  cases m <;> fin_cases i <;>
    simp [characterGLR, characterB0R, realRowImage, characterGL, characterB0,
      πbR, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] <;> ring

theorem characterGLR_image (m : Mode) (N : Set R4) :
    characterGLR m '' N = characterB0R m '' (πbR '' N) := by
  rw [Set.image_image, characterGLR_factorization]
  rfl

theorem characterB0R_forward (s : Fin 3) :
    characterB0R (![Mode.uF, Mode.vF, Mode.wF] s) = realRowImage (b0F s) := by
  fin_cases s <;> rfl

theorem characterB0R_reverse (s : Fin 3) :
    characterB0R (![Mode.uR, Mode.vR, Mode.wR] s) = realRowImage (b0R s) := by
  fin_cases s <;> rfl

/-- Genuine three-dimensional mixed volume (real volume polarization). -/
abbrev MV3 := setMixedVolume

def MV_F_b0 (M : Set R3) : ℝ := polytopeCharacteristicMV b0F M
def MV_R_b0 (M : Set R3) : ℝ := polytopeCharacteristicMV b0R M

/-- Forward mixed volume of the three actual GL₂ character images. -/
def MV_F_GL2 (N : Set R4) : ℝ :=
  MV3 (characterGLR .uF '' N) (characterGLR .vF '' N) (characterGLR .wF '' N)

/-- Reverse mixed volume of the three actual GL₂ character images. -/
def MV_R_GL2 (N : Set R4) : ℝ :=
  MV3 (characterGLR .uR '' N) (characterGLR .vR '' N) (characterGLR .wR '' N)

/-- The projection identity holds for every real set, including the empty set. -/
theorem mvF_GL2_eq_mvF_b0 (N : Set R4) : MV_F_GL2 N = MV_F_b0 (πbR '' N) := by
  simp only [MV_F_GL2, characterGLR_image]
  rfl

/-- The reverse projection identity also needs no lattice hypothesis. -/
theorem mvR_GL2_eq_mvR_b0 (N : Set R4) : MV_R_GL2 N = MV_R_b0 (πbR '' N) := by
  simp only [MV_R_GL2, characterGLR_image]
  rfl

/-- Unit forward mixed volume already forces projected affine dimension at least two. -/
theorem two_le_projected_dimension {N : Set R4} (hN : IsLatticePolytope4 N)
    (hF : MV_F_GL2 N = 1) :
    2 ≤ Module.finrank ℝ (affineSpan ℝ (πbR '' N)).direction := by
  obtain ⟨A, hA⟩ := projection_isLatticePolytope hN
  rw [mvF_GL2_eq_mvF_b0, MV_F_b0, hA, polytopeCharacteristicMV_hull] at hF
  rw [hA]
  exact b0_two_le_hull_dimension_of_unit hF

/-- The unconditional 4D quotient mixed-volume classification. -/
theorem thm_4d_quotient_polytopes (N : Set R4) (hN : IsLatticePolytope4 N) :
    (MV_F_GL2 N = 1 ∧ MV_R_GL2 N = 1) ↔
      IsLatticeTranslateOf (πbR '' N) b0B1 ∨
      IsLatticeTranslateOf (πbR '' N) b0B2 ∨
      IsLatticeTranslateOf (πbR '' N) b0B3 ∨
      IsLatticeTranslateOf (πbR '' N) b0B4 := by
  constructor
  · intro h
    exact (thm_polytopes_b0 _ (projection_isLatticePolytope hN)).mp
      ⟨(by omega : 1 ≤ 2).trans (two_le_projected_dimension hN h.1),
        (mvF_GL2_eq_mvF_b0 N).symm.trans h.1,
        (mvR_GL2_eq_mvR_b0 N).symm.trans h.2⟩
  · intro h
    obtain ⟨_, hF, hR⟩ := (thm_polytopes_b0 _ (projection_isLatticePolytope hN)).mpr h
    exact ⟨(mvF_GL2_eq_mvF_b0 N).trans hF, (mvR_GL2_eq_mvR_b0 N).trans hR⟩

/-! ## Integral points and support reduction in the real ambient space -/

private def bFacets : Fin 4 → Finset (Z3 × ℤ)
  | 0 => {(![-1, 0, 0], 0), (![1, 1, 0], 1),
      (![0, -1, -1], -1), (![0, 0, 1], 1)}
  | 1 => {(![0, 0, -1], 0), (![0, 1, 1], 1),
      (![-1, -1, 0], -1), (![1, 0, 0], 1)}
  | 2 => {(![1, 1, 1], 2), (![-1, -1, -1], -2),
      (![-1, 0, 0], 0), (![0, 0, 1], 1), (![1, 0, -1], 0)}
  | 3 => {(![1, 1, 1], 2), (![-1, -1, -1], -2),
      (![0, 0, -1], 0), (![1, 0, 0], 1), (![-1, 0, 1], 0)}

private def bRegion (r : Fin 4) : Set R3 :=
  {x | ∀ f ∈ bFacets r, dotProduct (embed f.1) x ≤ (f.2 : ℝ)}

private theorem bRegion_convex (r : Fin 4) : Convex ℝ (bRegion r) := by
  intro x hx y hy a b ha hb hab f hf
  exact convex_halfSpace_le (dotProductBilin ℝ ℝ (embed f.1)).isLinear (f.2 : ℝ)
    (hx f hf) (hy f hf) ha hb hab

private theorem bVertices_facets : ∀ r : Fin 4, ∀ v ∈ bVertices r,
    ∀ f ∈ bFacets r, dotProduct f.1 v ≤ f.2 := by
  decide

/-- The real hulls have exactly the displayed integral points. -/
theorem bVertices_latticeSaturated (r : Fin 4) : LatticeSaturated (bVertices r) := by
  intro x hx
  have hsub : embed '' (bVertices r : Set Z3) ⊆ bRegion r := by
    rintro _ ⟨v, hv, rfl⟩ f hf
    have hvf := bVertices_facets r v hv f hf
    simp [dotProduct, Fin.sum_univ_succ, embed] at hvf ⊢
    exact_mod_cast hvf
  have hh : embed x ∈ bRegion r := convexHull_min hsub (bRegion_convex r) hx
  have hi : ∀ f ∈ bFacets r, dotProduct f.1 x ≤ f.2 := by
    intro f hf
    have hhf := hh f hf
    simp [dotProduct, Fin.sum_univ_succ, embed] at hhf ⊢
    exact_mod_cast hhf
  fin_cases r <;>
    simp [bFacets, dotProduct, Fin.sum_univ_succ] at hi <;>
    simp [bVertices, funext_iff, Fin.forall_fin_succ] <;> omega

/-- Convert the named-polytope conclusion to the index used by the symmetry module. -/
theorem quotient_translate_index (N : Set R4) (hN : IsLatticePolytope4 N)
    (h : MV_F_GL2 N = 1 ∧ MV_R_GL2 N = 1) :
    ∃ r : Fin 4, IsLatticeTranslateOf (πbR '' N) (bVertices r) := by
  rcases (thm_4d_quotient_polytopes N hN).mp h with h | h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩

/-- Every integral point of a translated real hull gives a translated support point. -/
theorem projected_point_mem_vertices {N : Set R4} {r : Fin 4} {t : Z3}
    (hN : πbR '' N = {embed t} + hull (bVertices r))
    {x : L4} (hx : embed4 x ∈ N) : piB x - t ∈ bVertices r := by
  apply bVertices_latticeSaturated r
  have hm : embed (piB x) ∈ {embed t} + hull (bVertices r) := by
    rw [← hN, ← piBR_embed4]
    exact Set.mem_image_of_mem _ hx
  obtain ⟨u, hu, v, hv, heq⟩ := Set.mem_add.mp hm
  have hut : u = embed t := Set.mem_singleton_iff.mp hu
  have hvx : v = embed (piB x - t) := by
    rw [map_sub]
    rw [hut] at heq
    exact eq_sub_of_add_eq' heq
  rwa [hvx] at hv

/-- End-to-end classification of every integral support contained in the polytope.
The normalization is precisely the existing T/J and Laurent-monomial normalization.
Multiples of `vDet` are powers of the inverse cross-ratio. -/
theorem polytope_support_classification (N : Set R4) (hN : IsLatticePolytope4 N)
    (h : MV_F_GL2 N = 1 ∧ MV_R_GL2 N = 1) :
    ∃ (r : Fin 4) (t : Z3),
      πbR '' N = {embed t} + hull (bVertices r) ∧
      ∀ x : L4, embed4 x ∈ N →
        piB x - t ∈ bVertices r ∧
        ∃ p ∈ classVertices r, ∃ n : ℤ,
          normalizeExponent r (x - sectionB t) = p + n • vDet := by
  obtain ⟨r, t, ht⟩ := quotient_translate_index N hN h
  refine ⟨r, t, ht, ?_⟩
  intro x hx
  have hm := projected_point_mem_vertices ht hx
  exact ⟨hm, support_reduction_translated r t x hm⟩

/-! ## Polynomial Newton polytopes -/

/-- Natural polynomial exponents viewed in the integral character lattice. -/
def polynomialExponent (d : Fin 4 →₀ ℕ) : L4 := fun i => d i

/-- The actual real Newton polytope of a polynomial in a,b,c,d. -/
def newtonPolytope4 {K : Type*} [CommSemiring K]
    (h : MvPolynomial (Fin 4) K) : Set R4 :=
  hull4 (h.support.image polynomialExponent)

theorem newtonPolytope4_isLatticePolytope4 {K : Type*} [CommSemiring K]
    {h : MvPolynomial (Fin 4) K} (hh : h ≠ 0) :
    IsLatticePolytope4 (newtonPolytope4 h) := by
  refine ⟨h.support.image polynomialExponent, ?_, rfl⟩
  exact Finset.Nonempty.image (MvPolynomial.support_nonempty.mpr hh) _

theorem polynomialExponent_mem_newtonPolytope4 {K : Type*} [CommSemiring K]
    {h : MvPolynomial (Fin 4) K} {d : Fin 4 →₀ ℕ} (hd : d ∈ h.support) :
    embed4 (polynomialExponent d) ∈ newtonPolytope4 h := by
  exact subset_convexHull ℝ _
    ⟨polynomialExponent d, Finset.mem_image.mpr ⟨d, hd, rfl⟩, rfl⟩

/-- Unit mixed volume excludes the zero polynomial, so no nonzero hypothesis is needed. -/
theorem polynomial_ne_zero_of_unit {K : Type*} [CommSemiring K]
    {h : MvPolynomial (Fin 4) K} (hF : MV_F_GL2 (newtonPolytope4 h) = 1) : h ≠ 0 := by
  intro hz
  subst h
  simp [MV_F_GL2, MV3, setMixedVolume, newtonPolytope4, hull4] at hF

/-- For every polynomial on the unit locus, all support terms normalize into
the four B₁ cosets or the three B₄ cosets, with arbitrary cross-ratio powers. -/
theorem thm_4d_quotient_classification {K : Type*} [CommSemiring K]
    (h : MvPolynomial (Fin 4) K)
    (hMV : MV_F_GL2 (newtonPolytope4 h) = 1 ∧ MV_R_GL2 (newtonPolytope4 h) = 1) :
    ∃ (r : Fin 4) (t : Z3),
      πbR '' newtonPolytope4 h = {embed t} + hull (bVertices r) ∧
      ∀ d ∈ h.support,
        piB (polynomialExponent d) - t ∈ bVertices r ∧
        ∃ p ∈ classVertices r, ∃ n : ℤ,
          normalizeExponent r (polynomialExponent d - sectionB t) = p + n • vDet := by
  obtain ⟨r, t, ht, hs⟩ := polytope_support_classification (newtonPolytope4 h)
    (newtonPolytope4_isLatticePolytope4 (polynomial_ne_zero_of_unit hMV.1)) hMV
  exact ⟨r, t, ht, fun d hd => hs _ (polynomialExponent_mem_newtonPolytope4 hd)⟩

/-! ## Equations with Laurent-polynomial coefficients in the cross-ratio

Unit coordinates express exactly the coordinate torus. The coefficient ring
`LaurentPolynomial K` embeds in `K(ρ)`; evaluation at a unit has no poles.
-/

/-- A Laurent character on the coordinate torus. -/
def torusMonomial {K : Type*} [Field K] (z : Fin 4 → Kˣ) (x : L4) : Kˣ :=
  ∏ i, z i ^ x i

def rhoUnit {K : Type*} [Field K] (z : Fin 4 → Kˣ) : Kˣ :=
  (z 1 * z 2) / (z 0 * z 3)

theorem torusMonomial_add {K : Type*} [Field K] (z : Fin 4 → Kˣ) (x y : L4) :
    torusMonomial z (x + y) = torusMonomial z x * torusMonomial z y := by
  simp [torusMonomial, zpow_add, Finset.prod_mul_distrib]

theorem torusMonomial_vDet {K : Type*} [Field K] (z : Fin 4 → Kˣ) (n : ℤ) :
    torusMonomial z (n • vDet) = rhoUnit z ^ (-n) := by
  simp [torusMonomial, rhoUnit, vDet, Fin.prod_univ_succ, div_eq_mul_inv, mul_zpow, zpow_neg]
  apply Units.ext
  simp [mul_comm, mul_left_comm, mul_assoc]
  ring

/-- The polynomial after the exact exponent normalization of the symmetry module. -/
def normalizedPolynomialEval {K : Type*} [Field K] (h : MvPolynomial (Fin 4) K)
    (r : Fin 4) (t : Z3) (z : Fin 4 → Kˣ) : K :=
  ∑ d ∈ h.support, h.coeff d *
    (torusMonomial z (normalizeExponent r (polynomialExponent d - sectionB t)) : K)

/-- The coordinate action of T composed with J when the selected polytope requires it. -/
def symmetryCoordinates {K : Type*} [Field K] (r : Fin 4) (z : Fin 4 → Kˣ) :
    Fin 4 → Kˣ := if r = 1 ∨ r = 2 then ![z 3, z 1, z 2, z 0] else z

theorem normalizeExponent_add_shift (r : Fin 4) (t : Z3) (x : L4) :
    normalizeExponent r (x - sectionB t) =
      (if r = 1 ∨ r = 2 then swapAD x else x) + normalizeExponent r (-sectionB t) := by
  fin_cases r <;> ext i <;> fin_cases i <;>
    simp [normalizeExponent, swapAD, transposeExponent, conjugateJExponent, sectionB,
      Matrix.vecHead, Matrix.vecTail] <;> ring

theorem torusMonomial_symmetry {K : Type*} [Field K]
    (r : Fin 4) (z : Fin 4 → Kˣ) (x : L4) :
    torusMonomial z (if r = 1 ∨ r = 2 then swapAD x else x) =
      torusMonomial (symmetryCoordinates r z) x := by
  by_cases hr : r = 1 ∨ r = 2
  · apply Units.ext
    simp [hr, torusMonomial, symmetryCoordinates, swapAD, transposeExponent,
      conjugateJExponent, Fin.prod_univ_succ, mul_comm, mul_left_comm, mul_assoc]
  · simp [hr, symmetryCoordinates]

/-- The normalized expression is the original polynomial after the stated symmetry,
multiplied by a Laurent monomial, which is everywhere nonzero on the torus. -/
theorem normalizedPolynomialEval_eq {K : Type*} [Field K]
    (h : MvPolynomial (Fin 4) K) (r : Fin 4) (t : Z3) (z : Fin 4 → Kˣ) :
    normalizedPolynomialEval h r t z =
      (torusMonomial z (normalizeExponent r (-sectionB t)) : K) *
        MvPolynomial.eval (fun i => (symmetryCoordinates r z i : K)) h := by
  rw [normalizedPolynomialEval, MvPolynomial.eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [normalizeExponent_add_shift, torusMonomial_add, torusMonomial_symmetry]
  simp [torusMonomial, polynomialExponent, mul_comm, mul_left_comm, mul_assoc]

/-- Equation-level equivalence, not just containment of supports. -/
theorem normalizedPolynomialEval_zero_iff {K : Type*} [Field K]
    (h : MvPolynomial (Fin 4) K) (r : Fin 4) (t : Z3) (z : Fin 4 → Kˣ) :
    normalizedPolynomialEval h r t z = 0 ↔
      MvPolynomial.eval (fun i => (symmetryCoordinates r z i : K)) h = 0 := by
  rw [normalizedPolynomialEval_eq, mul_eq_zero]
  simp

/-- Inclusion of the coefficient expressions into the rational function field. -/
def laurentToRatFunc {K : Type*} [Field K] : LaurentPolynomial K →+* RatFunc K :=
  LaurentPolynomial.eval₂ (algebraMap K (RatFunc K))
    (Units.mk0 RatFunc.X RatFunc.X_ne_zero)

theorem laurentToRatFunc_monomial {K : Type*} [Field K] (c : K) (n : ℤ) :
    laurentToRatFunc (LaurentPolynomial.C c * LaurentPolynomial.T n) =
      algebraMap K (RatFunc K) c * RatFunc.X ^ n := by
  simp [laurentToRatFunc, LaurentPolynomial.eval₂_C_mul_T]

/-- Support cosets give actual Laurent-polynomial coefficient functions,
uniformly at every point of the coordinate torus. -/
theorem polynomial_laurent_normal_form {K : Type*} [Field K]
    (h : MvPolynomial (Fin 4) K) (r : Fin 4) (t : Z3)
    (hs : ∀ d ∈ h.support, ∃ p ∈ classVertices r, ∃ n : ℤ,
      normalizeExponent r (polynomialExponent d - sectionB t) = p + n • vDet) :
    ∃ F : L4 → LaurentPolynomial K, ∀ z : Fin 4 → Kˣ,
      normalizedPolynomialEval h r t z =
        ∑ p ∈ classVertices r,
          LaurentPolynomial.eval₂ (RingHom.id K) (rhoUnit z) (F p) *
            (torusMonomial z p : K) := by
  classical
  have hs' : ∀ d, ∃ (p : L4) (n : ℤ), d ∈ h.support →
      p ∈ classVertices r ∧
        normalizeExponent r (polynomialExponent d - sectionB t) = p + n • vDet := by
    intro d
    by_cases hd : d ∈ h.support
    · obtain ⟨p, hp, n, hn⟩ := hs d hd
      exact ⟨p, n, fun _ => ⟨hp, hn⟩⟩
    · exact ⟨0, 0, fun hd' => (hd hd').elim⟩
  choose p n hp using hs'
  let F : L4 → LaurentPolynomial K := fun q => ∑ d ∈ h.support,
    if p d = q then LaurentPolynomial.C (h.coeff d) * LaurentPolynomial.T (-n d) else 0
  refine ⟨F, ?_⟩
  intro z
  have hterm : ∀ d ∈ h.support,
      h.coeff d * (torusMonomial z
        (normalizeExponent r (polynomialExponent d - sectionB t)) : K) =
      ∑ q ∈ classVertices r,
        (if p d = q then h.coeff d * ((rhoUnit z ^ (-n d) : Kˣ) : K) else 0) *
          (torusMonomial z q : K) := by
    intro d hd
    rw [Finset.sum_eq_single (p d)]
    · rw [(hp d hd).2, torusMonomial_add, torusMonomial_vDet]
      simp only [ite_true, Units.val_mul]
      ring
    · intro q _ hq
      simp [Ne.symm hq]
    · exact fun hn => (hn (hp d hd).1).elim
  calc
    normalizedPolynomialEval h r t z =
        ∑ d ∈ h.support, ∑ q ∈ classVertices r,
          (if p d = q then h.coeff d * ((rhoUnit z ^ (-n d) : Kˣ) : K) else 0) *
            (torusMonomial z q : K) := Finset.sum_congr rfl hterm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      simp only [F, map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      split_ifs <;> simp [LaurentPolynomial.eval₂_C_mul_T]

/-- Explicit Class B₁/B₄ equations for every polynomial on the mixed-volume unit locus.
The alternatives use the same r,t normalization as the support classification. -/
theorem polynomial_class_equations {K : Type*} [Field K]
    (h : MvPolynomial (Fin 4) K)
    (hMV : MV_F_GL2 (newtonPolytope4 h) = 1 ∧ MV_R_GL2 (newtonPolytope4 h) = 1) :
    ∃ (r : Fin 4) (t : Z3),
      (∃ F : Fin 4 → LaurentPolynomial K, ∀ z : Fin 4 → Kˣ,
        normalizedPolynomialEval h r t z =
          LaurentPolynomial.eval₂ (RingHom.id K) (rhoUnit z) (F 0) * (z 3 : K) +
          LaurentPolynomial.eval₂ (RingHom.id K) (rhoUnit z) (F 1) * (z 2 : K) +
          LaurentPolynomial.eval₂ (RingHom.id K) (rhoUnit z) (F 2) * (z 2 : K) * (z 3 : K) +
          LaurentPolynomial.eval₂ (RingHom.id K) (rhoUnit z) (F 3) * (z 0 : K) * (z 3 : K)) ∨
      (∃ F : Fin 3 → LaurentPolynomial K, ∀ z : Fin 4 → Kˣ,
        normalizedPolynomialEval h r t z =
          LaurentPolynomial.eval₂ (RingHom.id K) (rhoUnit z) (F 0) * (z 0 : K) +
          LaurentPolynomial.eval₂ (RingHom.id K) (rhoUnit z) (F 1) * (z 1 : K) +
          LaurentPolynomial.eval₂ (RingHom.id K) (rhoUnit z) (F 2) * (z 2 : K)) := by
  obtain ⟨r, t, _, hs⟩ := thm_4d_quotient_classification h hMV
  obtain ⟨F, hF⟩ := polynomial_laurent_normal_form h r t (fun d hd => (hs d hd).2)
  refine ⟨r, t, ?_⟩
  by_cases hr : r = 0 ∨ r = 1
  · left
    refine ⟨![F ![0, 0, 0, 1], F ![0, 0, 1, 0], F ![0, 0, 1, 1], F ![1, 0, 0, 1]], ?_⟩
    intro z
    rw [hF]
    simp [classVertices, hr, classB1Vertices, torusMonomial, Fin.prod_univ_succ]
    ring
  · right
    refine ⟨![F ![1, 0, 0, 0], F ![0, 1, 0, 0], F ![0, 0, 1, 0]], ?_⟩
    intro z
    rw [hF]
    simp [classVertices, hr, classB4Vertices, torusMonomial, Fin.prod_univ_succ]
    ring

end IntegrableSystems.Simplex.TetrahedronQuotient4DPolytopes
