module

public import IntegrableSystems.Simplex.ThreeFold.ClassB1Arb
public import IntegrableSystems.Simplex.ThreeFold.ClassB4Arb
public import Mathlib.Analysis.Convex.Hull
public import IntegrableSystems.Simplex.TGL2BirCurve.Curves

/-!
# The integer character quotient for GL₂ three-folds

The character bases below are exactly the b0 bases in
`scripts/cas/gauge_class7/mv.py` (rows a,c,d), extended to GL₂ (rows a,b,c,d).
The sign convention is `vDet = (1,-1,-1,1)`; the character of `bc/(ad)` is
`-vDet`, which generates the same kernel.

This module is independent of `TetrahedronLinearization` and
`TetrahedronPolytopes`. All local-map domains retain the nonvanishing
conditions of the existing arbitrary-degree solvers.
-/

@[expose] public section

set_option autoImplicit false

namespace IntegrableSystems.Simplex.TetrahedronQuotient4D

open Matrix

abbrev L4 := Fin 4 → ℤ
abbrev L3 := Fin 3 → ℤ

/-- Slot and direction of a local character matrix. -/
inductive Mode | uF | vF | wF | uR | vR | wR
  deriving DecidableEq

/-- The six b0 character matrices, in the recorded integer bases. -/
def characterB0 : Mode → Matrix (Fin 3) (Fin 3) ℤ
  | .uF => !![-1, 0, 0; -1, 0, 0; 0, -1, 0]
  | .vF => !![1, 0, 0; 0, 0, 0; 0, 0, -1]
  | .wF => !![0, 1, 0; 0, 0, 1; 0, 0, 1]
  | .uR => !![-1, 0, -1; 0, -1, 0; 0, -1, 0]
  | .vR => !![1, 0, 1; 1, 0, 0; 0, 0, -1]
  | .wR => !![0, 1, 0; 0, 1, 0; 0, 0, 1]

/-- The six GL₂ character matrices, with rows a,b,c,d. -/
def characterGL : Mode → Matrix (Fin 4) (Fin 3) ℤ
  | .uF => !![-1, 0, 0; 0, -1, 0; -1, 0, 0; 0, -1, 0]
  | .vF => !![1, 0, 0; 1, 0, -1; 0, 0, 0; 0, 0, -1]
  | .wF => !![0, 1, 0; 0, 1, 0; 0, 0, 1; 0, 0, 1]
  | .uR => !![-1, 0, -1; -1, 0, -1; 0, -1, 0; 0, -1, 0]
  | .vR => !![1, 0, 1; 0, 0, 0; 1, 0, 0; 0, 0, -1]
  | .wR => !![0, 1, 0; 0, 0, 1; 0, 1, 0; 0, 0, 1]

def vDet : L4 := ![1, -1, -1, 1]

def piB (x : L4) : L3 := ![x 0 + x 1, x 2 - x 1, x 3 + x 1]

def sectionB (y : L3) : L4 := ![y 0, 0, y 1, y 2]

/-- Matrix of piB acting on column vectors. -/
def piMatrix : Matrix (Fin 3) (Fin 4) ℤ :=
  !![1, 1, 0, 0; 0, -1, 1, 0; 0, 1, 0, 1]

theorem piB_sectionB (y : L3) : piB (sectionB y) = y := by
  ext i
  fin_cases i <;> simp [piB, sectionB]

theorem piB_surjective : Function.Surjective piB :=
  fun y => ⟨sectionB y, piB_sectionB y⟩

theorem piB_add (x y : L4) : piB (x + y) = piB x + piB y := by
  ext i
  fin_cases i <;> simp [piB] <;> ring

theorem piB_smul (n : ℤ) (x : L4) : piB (n • x) = n • piB x := by
  ext i
  fin_cases i <;> simp [piB] <;> ring

theorem piB_decomposition (x : L4) : x = sectionB (piB x) + (-x 1) • vDet := by
  ext i
  fin_cases i <;> simp [piB, sectionB, vDet]

theorem piB_kernel (x : L4) : piB x = 0 ↔ ∃ n : ℤ, x = n • vDet := by
  constructor
  · intro h
    refine ⟨-x 1, ?_⟩
    have hs : sectionB (0 : L3) = 0 := by
      ext i
      fin_cases i <;> rfl
    simpa only [h, hs, zero_add] using piB_decomposition x
  · rintro ⟨n, rfl⟩
    ext i
    fin_cases i <;> simp [piB, vDet]

theorem piB_fiber (x y : L4) : piB x = piB y ↔ ∃ n : ℤ, x = y + n • vDet := by
  constructor
  · intro h
    refine ⟨-x 1 + y 1, ?_⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    ext i
    fin_cases i <;> simp [piB, vDet] at h0 h1 h2 ⊢ <;> omega
  · rintro ⟨n, rfl⟩
    rw [piB_add, piB_smul]
    have hz : piB vDet = 0 := (piB_kernel vDet).mpr ⟨1, by simp⟩
    simp [hz]

/-- Exact common left-kernel identity, for all six matrices. -/
theorem common_left_kernel : ∀ m, vDet ᵥ* characterGL m = 0 := by
  intro m
  cases m <;> decide

/-- Exact matrix factorization in the recorded bases. -/
theorem character_factorization :
    ∀ m, characterGL m = piMatrix.transpose * characterB0 m := by
  intro m
  cases m <;> decide

/-- Pointwise form of the factorization; no mixed-volume invariance is assumed. -/
theorem character_quotient (m : Mode) (x : L4) :
    x ᵥ* characterGL m = piB x ᵥ* characterB0 m := by
  cases m <;> ext i <;> fin_cases i <;>
    simp [characterGL, characterB0, piB, vecMul, dotProduct,
      Fin.sum_univ_succ] <;> ring

/-- Literal equality of image sets; in particular valid for every finite support. -/
theorem image_quotient (m : Mode) (N : Set L4) :
    (fun x => x ᵥ* characterGL m) '' N =
      (fun y => y ᵥ* characterB0 m) '' (piB '' N) := by
  rw [Set.image_image]
  congr 1
  funext x
  exact character_quotient m x

/-- The same equality for any subsequent hull operation, including convex hull. -/
theorem hull_image_quotient {P : Type*} (hull : Set L3 → P) (m : Mode) (N : Set L4) :
    hull ((fun x => x ᵥ* characterGL m) '' N) =
      hull ((fun y => y ᵥ* characterB0 m) '' (piB '' N)) :=
  congrArg hull (image_quotient m N)

def mixedGL {A : Type*} (MV : Set L3 → Set L3 → Set L3 → A)
    (f : Bool) (N : Set L4) : A :=
  MV ((fun x => x ᵥ* characterGL (if f then .uF else .uR)) '' N)
    ((fun x => x ᵥ* characterGL (if f then .vF else .vR)) '' N)
    ((fun x => x ᵥ* characterGL (if f then .wF else .wR)) '' N)

def mixedB0 {A : Type*} (MV : Set L3 → Set L3 → Set L3 → A)
    (f : Bool) (N : Set L3) : A :=
  MV ((fun x => x ᵥ* characterB0 (if f then .uF else .uR)) '' N)
    ((fun x => x ᵥ* characterB0 (if f then .vF else .vR)) '' N)
    ((fun x => x ᵥ* characterB0 (if f then .wF else .wR)) '' N)

/-- Forward and reverse equalities for an entirely arbitrary functional. -/
theorem mixed_quotient {A : Type*} (MV : Set L3 → Set L3 → Set L3 → A)
    (f : Bool) (N : Set L4) : mixedGL MV f N = mixedB0 MV f (piB '' N) := by
  simp only [mixedGL, mixedB0, image_quotient]


/-! ## Integral supports and the monomial symmetries -/

/-- Lattice points of the four surviving b0 polytopes, in paper order. -/
def bVertices : Fin 4 → Finset L3
  | 0 => {![0, 0, 1], ![0, 1, 0], ![0, 1, 1], ![1, 0, 1]}
  | 1 => {![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 1, 0]}
  | 2 => {![0, 1, 1], ![0, 2, 0], ![1, 0, 1]}
  | 3 => {![0, 2, 0], ![1, 0, 1], ![1, 1, 0]}

/-- Actual rational convex polytopes; no convex hull over the integers is used. -/
def bPolytope (r : Fin 4) : Set (Fin 3 → ℚ) :=
  convexHull ℚ ((fun x : L3 => fun i => (x i : ℚ)) '' (bVertices r : Set L3))

def classB1Vertices : Finset L4 :=
  {![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 0, 1, 1], ![1, 0, 0, 1]}

def classB4Vertices : Finset L4 :=
  {![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]}

/-- Transpose of a GL₂ block acts by exchanging the b and c exponents. -/
def transposeExponent (x : L4) : L4 := ![x 0, x 2, x 1, x 3]

/-- Conjugation by J exchanges a with d and b with c. -/
def conjugateJExponent (x : L4) : L4 := ![x 3, x 2, x 1, x 0]

/-- The composition of transpose and J-conjugation exchanges a and d. -/
def swapAD (x : L4) : L4 := transposeExponent (conjugateJExponent x)

theorem exponent_symmetries_involutive (x : L4) :
    transposeExponent (transposeExponent x) = x ∧
      conjugateJExponent (conjugateJExponent x) = x ∧
      transposeExponent vDet = vDet ∧ conjugateJExponent vDet = vDet := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> rfl

/-- For B₂ use T composed with J; for B₃ additionally divide by c;
for B₄ divide by c. These are literal Laurent monomial operations. -/
def normalizeExponent (r : Fin 4) (x : L4) : L4 :=
  (if r = 1 ∨ r = 2 then swapAD x else x) -
    (if r = 2 ∨ r = 3 then ![0, 0, 1, 0] else 0)

def normalizeB (r : Fin 4) (y : L3) : L3 :=
  (if r = 1 ∨ r = 2 then ![y 2, y 1, y 0] else y) -
    (if r = 2 ∨ r = 3 then ![0, 1, 0] else 0)

def classVertices (r : Fin 4) : Finset L4 :=
  if r = 0 ∨ r = 1 then classB1Vertices else classB4Vertices

theorem piB_normalize (r : Fin 4) (x : L4) :
    piB (normalizeExponent r x) = normalizeB r (piB x) := by
  fin_cases r <;> ext i <;> fin_cases i <;>
    simp [normalizeExponent, normalizeB, swapAD, transposeExponent,
      conjugateJExponent, piB] <;> ring

theorem normalized_vertices : ∀ r : Fin 4,
    (bVertices r).image (normalizeB r) = (classVertices r).image piB := by
  decide

/-- A support point over any of B₁,…,B₄ becomes exactly a class monomial
plus an integer multiple of vDet under the stated symmetries. -/
theorem support_reduction (r : Fin 4) (x : L4) (hx : piB x ∈ bVertices r) :
    ∃ p ∈ classVertices r, ∃ n : ℤ, normalizeExponent r x = p + n • vDet := by
  have h : piB (normalizeExponent r x) ∈ (classVertices r).image piB := by
    rw [piB_normalize, ← normalized_vertices]
    exact Finset.mem_image.mpr ⟨piB x, hx, rfl⟩
  obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp h
  obtain ⟨n, hn⟩ := (piB_fiber (normalizeExponent r x) p).mp heq.symm
  exact ⟨p, hp, n, hn⟩

/-- Translation of a Newton support is Laurent monomial multiplication. -/
theorem support_reduction_translated (r : Fin 4) (t : L3) (x : L4)
    (hx : piB x - t ∈ bVertices r) :
    ∃ p ∈ classVertices r, ∃ n : ℤ,
      normalizeExponent r (x - sectionB t) = p + n • vDet := by
  apply support_reduction
  convert hx using 1
  ext i
  fin_cases i <;> simp [piB, sectionB] <;> ring

/-- Class B₁ has precisely the four cosets d,c,cd,ad. -/
theorem classB1_support_iff (x : L4) :
    piB x ∈ bVertices 0 ↔ ∃ p ∈ classB1Vertices, ∃ n : ℤ, x = p + n • vDet := by
  constructor
  · intro hx
    simpa [normalizeExponent, classVertices] using support_reduction 0 x hx
  · rintro ⟨p, hp, n, rfl⟩
    have h := (piB_fiber (p + n • vDet) p).mpr ⟨n, rfl⟩
    rw [h]
    have heq : classB1Vertices.image piB = bVertices 0 := by decide
    rw [← heq]
    exact Finset.mem_image.mpr ⟨p, hp, rfl⟩

/-- All B₄ monomials, including arbitrary rho powers, have total degree one. -/
theorem classB4_homogeneous (x : L4)
    (hx : ∃ p ∈ classB4Vertices, ∃ n : ℤ, x = p + n • vDet) :
    ∑ i, x i = 1 := by
  obtain ⟨p, hp, n, rfl⟩ := hx
  simp only [classB4Vertices, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;>
    simp [vDet, Fin.sum_univ_succ]


/-! The lattice-point statements below connect support reduction to the actual
convex polytopes, including points that were not initially specified as vertices. -/

private def facets : Fin 4 → Finset (L3 × ℤ)
  | 0 => {(![-1, 0, 0], 0), (![1, 1, 0], 1),
      (![0, -1, -1], -1), (![0, 0, 1], 1)}
  | 1 => {(![0, 0, -1], 0), (![0, 1, 1], 1),
      (![-1, -1, 0], -1), (![1, 0, 0], 1)}
  | 2 => {(![1, 1, 1], 2), (![-1, -1, -1], -2),
      (![-1, 0, 0], 0), (![0, 0, 1], 1), (![1, 0, -1], 0)}
  | 3 => {(![1, 1, 1], 2), (![-1, -1, -1], -2),
      (![0, 0, -1], 0), (![1, 0, 0], 1), (![-1, 0, 1], 0)}

def cast3 (x : L3) : Fin 3 → ℚ := fun i => x i

private def facetRegion (r : Fin 4) : Set (Fin 3 → ℚ) :=
  {x | ∀ f ∈ facets r, dotProduct (cast3 f.1) x ≤ (f.2 : ℚ)}

private theorem facetRegion_convex (r : Fin 4) : Convex ℚ (facetRegion r) := by
  intro x hx y hy a b ha hb hab f hf
  exact convex_halfSpace_le (dotProductBilin ℚ ℚ (cast3 f.1)).isLinear (f.2 : ℚ)
    (hx f hf) (hy f hf) ha hb hab

private theorem vertices_facets : ∀ r : Fin 4, ∀ v ∈ bVertices r,
    ∀ f ∈ facets r, dotProduct f.1 v ≤ f.2 := by
  decide

/-- Each listed polytope has no additional integral points. -/
theorem bPolytope_lattice_points (r : Fin 4) (x : L3) :
    cast3 x ∈ bPolytope r ↔ x ∈ bVertices r := by
  constructor
  · intro hx
    have hsub : (fun y : L3 => cast3 y) '' (bVertices r : Set L3) ⊆ facetRegion r := by
      rintro _ ⟨v, hv, rfl⟩ f hf
      have hvf := vertices_facets r v hv f hf
      simp only [dotProduct, Fin.sum_univ_succ, cast3] at hvf ⊢
      exact_mod_cast hvf
    have hh : cast3 x ∈ facetRegion r :=
      convexHull_min hsub (facetRegion_convex r) hx
    have hi : ∀ f ∈ facets r, dotProduct f.1 x ≤ f.2 := by
      intro f hf
      have hhf := hh f hf
      simp only [dotProduct, Fin.sum_univ_succ, cast3] at hhf ⊢
      exact_mod_cast hhf
    fin_cases r <;>
      simp [facets, dotProduct, Fin.sum_univ_succ] at hi <;>
      simp [bVertices, funext_iff, Fin.forall_fin_succ] <;> omega
  · intro hx
    exact subset_convexHull ℚ _ (Set.mem_image_of_mem _ hx)

/-- Support reduction applies to every integral point over the convex polytope. -/
theorem polytope_support_reduction (r : Fin 4) (x : L4)
    (hx : cast3 (piB x) ∈ bPolytope r) :
    ∃ p ∈ classVertices r, ∃ n : ℤ, normalizeExponent r x = p + n • vDet :=
  support_reduction r x ((bPolytope_lattice_points r (piB x)).mp hx)

/-! ## Rational coordinates (uniform in the coefficient functions)

Specializing `F r` to evaluation of a polynomial or rational function gives
rational formulas, with the displayed nonvanishing conditions. The inverse
coordinate is always the actual cross-ratio, not a freely assigned label.
-/

open IntegrableSystems.Simplex.ThreeFold

section Charts

variable {K : Type*} [Field K]

/-- Coefficients may in particular be evaluations of arbitrary rational functions. -/
def b1Equation (F : Fin 4 → K → K) (M : Matrix (Fin 2) (Fin 2) K) : Prop :=
  F 0 (crossRatio M) * M 1 1 + F 1 (crossRatio M) * M 1 0 +
    F 2 (crossRatio M) * M 1 0 * M 1 1 + F 3 (crossRatio M) * M 0 0 * M 1 1 = 0

def b4Equation (F : Fin 3 → K → K) (M : Matrix (Fin 2) (Fin 2) K) : Prop :=
  F 0 (crossRatio M) * M 0 0 + F 1 (crossRatio M) * M 0 1 +
    F 2 (crossRatio M) * M 1 0 = 0

/-- Free coordinates rho,c,d, with a solved linearly and b recovered from rho. -/
def b1Chart (F : Fin 4 → K → K) (r c d : K) : Matrix (Fin 2) (Fin 2) K :=
  let a := -(F 0 r * d + F 1 r * c + F 2 r * c * d) / (F 3 r * d)
  !![a, r * a * d / c; c, d]

def b1ChartDomain (F : Fin 4 → K → K) (r c d : K) : Prop :=
  c ≠ 0 ∧ d ≠ 0 ∧ F 3 r ≠ 0 ∧
    F 0 r * d + F 1 r * c + F 2 r * c * d ≠ 0 ∧ r ≠ 1

/-- The chart lands in GL₂, has the specified cross-ratio, and satisfies the equation. -/
theorem b1Chart_spec (F : Fin 4 → K → K) {r c d : K}
    (h : b1ChartDomain F r c d) :
    crossRatio (b1Chart F r c d) = r ∧
      b1Equation F (b1Chart F r c d) ∧ (b1Chart F r c d).det ≠ 0 := by
  obtain ⟨hc, hd, hF, hn, hr⟩ := h
  let a := -(F 0 r * d + F 1 r * c + F 2 r * c * d) / (F 3 r * d)
  have ha : a ≠ 0 := div_ne_zero (neg_ne_zero.mpr hn) (mul_ne_zero hF hd)
  have hcr : crossRatio (b1Chart F r c d) = r := by
    change (r * a * d / c * c) / (a * d) = r
    field_simp
  refine ⟨hcr, ?_, ?_⟩
  · unfold b1Equation
    rw [hcr]
    change F 0 r * d + F 1 r * c + F 2 r * c * d + F 3 r * a * d = 0
    dsimp [a]
    field_simp
    ring
  · rw [Matrix.det_fin_two]
    change a * d - (r * a * d / c) * c ≠ 0
    rw [div_mul_cancel₀ _ hc]
    have heq : a * d - r * a * d = (1 - r) * a * d := by ring
    rw [heq]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hr)) ha) hd

/-- Every point on the explicit open subset is recovered by the rational chart. -/
theorem b1Chart_inverse (F : Fin 4 → K → K) (M : Matrix (Fin 2) (Fin 2) K)
    (ha0 : M 0 0 ≠ 0) (hc : M 1 0 ≠ 0) (hd : M 1 1 ≠ 0)
    (hF : F 3 (crossRatio M) ≠ 0) (h : b1Equation F M) :
    b1Chart F (crossRatio M) (M 1 0) (M 1 1) = M := by
  have ha : -(F 0 (crossRatio M) * M 1 1 + F 1 (crossRatio M) * M 1 0 +
      F 2 (crossRatio M) * M 1 0 * M 1 1) /
      (F 3 (crossRatio M) * M 1 1) = M 0 0 := by
    apply (div_eq_iff (mul_ne_zero hF hd)).mpr
    dsimp [b1Equation] at h
    linear_combination -h
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha
  · change crossRatio M * _ * M 1 1 / M 1 0 = M 0 1
    rw [ha]
    simp only [crossRatio]
    field_simp
  · rfl
  · rfl

/-- Free coordinates rho,b,c for the homogeneous class. -/
def b4Chart (F : Fin 3 → K → K) (r b c : K) : Matrix (Fin 2) (Fin 2) K :=
  let a := -(F 1 r * b + F 2 r * c) / F 0 r
  !![a, b; c, b * c / (r * a)]

def b4ChartDomain (F : Fin 3 → K → K) (r b c : K) : Prop :=
  r ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ F 0 r ≠ 0 ∧ F 1 r * b + F 2 r * c ≠ 0 ∧ r ≠ 1

theorem b4Chart_spec (F : Fin 3 → K → K) {r b c : K}
    (h : b4ChartDomain F r b c) :
    crossRatio (b4Chart F r b c) = r ∧
      b4Equation F (b4Chart F r b c) ∧ (b4Chart F r b c).det ≠ 0 := by
  obtain ⟨hr, hb, hc, hF, hn, hr1⟩ := h
  let a := -(F 1 r * b + F 2 r * c) / F 0 r
  have ha : a ≠ 0 := div_ne_zero (neg_ne_zero.mpr hn) hF
  have hcr : crossRatio (b4Chart F r b c) = r := by
    change b * c / (a * (b * c / (r * a))) = r
    field_simp
  refine ⟨hcr, ?_, ?_⟩
  · unfold b4Equation
    rw [hcr]
    change F 0 r * a + F 1 r * b + F 2 r * c = 0
    dsimp [a]
    field_simp
    ring
  · rw [Matrix.det_fin_two]
    change a * (b * c / (r * a)) - b * c ≠ 0
    have heq : a * (b * c / (r * a)) - b * c = (1 - r) * b * c / r := by
      field_simp
    rw [heq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero
      (sub_ne_zero.mpr (Ne.symm hr1)) hb) hc) hr

theorem b4Chart_inverse (F : Fin 3 → K → K) (M : Matrix (Fin 2) (Fin 2) K)
    (ha : M 0 0 ≠ 0) (hb : M 0 1 ≠ 0) (hc : M 1 0 ≠ 0) (hd : M 1 1 ≠ 0)
    (hF : F 0 (crossRatio M) ≠ 0) (h : b4Equation F M) :
    b4Chart F (crossRatio M) (M 0 1) (M 1 0) = M := by
  have heq : -(F 1 (crossRatio M) * M 0 1 + F 2 (crossRatio M) * M 1 0) /
      F 0 (crossRatio M) = M 0 0 := by
    apply (div_eq_iff hF).mpr
    dsimp [b4Equation] at h
    linear_combination -h
  ext i j
  fin_cases i <;> fin_cases j
  · exact heq
  · rfl
  · rfl
  · change M 0 1 * M 1 0 / (crossRatio M * _) = M 1 1
    rw [heq]
    simp only [crossRatio]
    field_simp

end Charts


/-! ## Existing arbitrary-degree forward solvers, with existence and uniqueness

These statements retain every nonvanishing condition of the imported solvers.
The reverse formulas and their separate nonvanishing domains are proved below.
Density/nonemptiness of these domains is not asserted by these pointwise results.
-/

open GroupTetrahedronMaps RefactorizationPrinciple TrackT.LaxEmbeddingBridge

section ForwardSolvers

universe u
variable {K E : Type u} [Field K] [Field E]

noncomputable def rationalB1Coefficients (ι : K →+* E)
    (F₀ F₁ F₂ F₃ : RatFunc K) : Fin 4 → E → E :=
  ![fun r => RatFunc.eval ι r F₀, fun r => RatFunc.eval ι r F₁,
    fun r => RatFunc.eval ι r F₂, fun r => RatFunc.eval ι r F₃]

noncomputable def rationalB4Coefficients (ι : K →+* E)
    (F₁ F₂ F₃ : RatFunc K) : Fin 3 → E → E :=
  ![fun r => RatFunc.eval ι r F₁, fun r => RatFunc.eval ι r F₂,
    fun r => RatFunc.eval ι r F₃]

/-- The rational chart uses exactly the existing Class B₁ equation. -/
theorem rationalB1_equation (ι : K →+* E) (F₀ F₁ F₂ F₃ : RatFunc K)
    (M : Matrix (Fin 2) (Fin 2) E) :
    b1Equation (rationalB1Coefficients ι F₀ F₁ F₂ F₃) M ↔
      ClassB1Arb.evalB1 ι F₀ M * M 1 1 + ClassB1Arb.evalB1 ι F₁ M * M 1 0 +
      ClassB1Arb.evalB1 ι F₂ M * M 1 0 * M 1 1 +
      ClassB1Arb.evalB1 ι F₃ M * M 0 0 * M 1 1 = 0 := Iff.rfl

/-- The rational chart uses exactly the existing Class B₄ equation. -/
theorem rationalB4_equation (ι : K →+* E) (F₁ F₂ F₃ : RatFunc K)
    (M : Matrix (Fin 2) (Fin 2) E) :
    b4Equation (rationalB4Coefficients ι F₁ F₂ F₃) M ↔
      ClassB4Arb.evalB4 ι F₁ M * M 0 0 + ClassB4Arb.evalB4 ι F₂ M * M 0 1 +
      ClassB4Arb.evalB4 ι F₃ M * M 1 0 = 0 := Iff.rfl

theorem classB1_forward_existsUnique (ι : K →+* E) (F₀ F₁ F₂ F₃ : RatFunc K)
    {q : Triple (Matrix (Fin 2) (Fin 2) E)}
    (hD : ClassB1Arb.B1Domain ι F₀ F₁ F₂ F₃ q) :
    ∃! q', LocalEquation id q q' ∧ ClassB1Arb.OnB1 ι F₀ F₁ F₂ F₃ q'.1 ∧
      ClassB1Arb.OnB1 ι F₀ F₁ F₂ F₃ q'.2.1 ∧ ClassB1Arb.OnB1 ι F₀ F₁ F₂ F₃ q'.2.2 := by
  have hs := ClassB1Arb.solveB1_spec ι F₀ F₁ F₂ F₃ hD
  refine ⟨ClassB1Arb.localMapB1 ι F₀ F₁ F₂ F₃ q, hs, ?_⟩
  intro q' hq'
  exact (ClassB1Arb.local_classB1_iff ι F₀ F₁ F₂ F₃ hD
    hq'.2.1 hq'.2.2.1 hq'.2.2.2).mp hq'.1

theorem classB4_forward_existsUnique (ι : K →+* E) (F₁ F₂ F₃ : RatFunc K)
    {q : Triple (Matrix (Fin 2) (Fin 2) E)}
    (hD : ClassB4Arb.B4Domain ι F₁ F₂ F₃ q) :
    ∃! q', LocalEquation id q q' ∧ ClassB4Arb.OnB4 ι F₁ F₂ F₃ q'.1 ∧
      ClassB4Arb.OnB4 ι F₁ F₂ F₃ q'.2.1 ∧ ClassB4Arb.OnB4 ι F₁ F₂ F₃ q'.2.2 := by
  have hs := ClassB4Arb.solveB4_spec ι F₁ F₂ F₃ hD
  refine ⟨ClassB4Arb.localMapB4 ι F₁ F₂ F₃ q, hs, ?_⟩
  intro q' hq'
  exact (ClassB4Arb.local_classB4_iff ι F₁ F₂ F₃ hD
    hq'.2.1 hq'.2.2.1 hq'.2.2.2).mp hq'.1

/-- Blockwise transpose, without exchanging the three slots. -/
def transposeTriple (q : Triple (Matrix (Fin 2) (Fin 2) E)) :
    Triple (Matrix (Fin 2) (Fin 2) E) := (q.1.transpose, q.2.1.transpose, q.2.2.transpose)

omit [Field E] in
theorem transposeTriple_involutive (q : Triple (Matrix (Fin 2) (Fin 2) E)) :
    transposeTriple (transposeTriple q) = q := by
  simp [transposeTriple]

theorem crossRatio_transpose (M : Matrix (Fin 2) (Fin 2) E) :
    crossRatio M.transpose = crossRatio M := by
  simp [crossRatio, mul_comm]

theorem localEquation_transposeTriple (q q' : Triple (Matrix (Fin 2) (Fin 2) E)) :
    LocalEquation id (transposeTriple q) (transposeTriple q') ↔ LocalEquation id q' q :=
  TGL2BirCurve.localEquation_transpose id q q'

/-- Transpose preserves Class B₄, exchanging F₂ and F₃. -/
theorem classB4_transpose_iff (ι : K →+* E) (F₁ F₂ F₃ : RatFunc K)
    (M : Matrix (Fin 2) (Fin 2) E) :
    ClassB4Arb.OnB4 ι F₁ F₃ F₂ M.transpose ↔ ClassB4Arb.OnB4 ι F₁ F₂ F₃ M := by
  simp only [ClassB4Arb.OnB4, ClassB4Arb.evalB4, crossRatio_transpose,
    Matrix.det_transpose, Matrix.transpose_apply]
  constructor
  · rintro ⟨hdet, ha, hd, h1, h3, h2, h⟩
    refine ⟨hdet, ha, hd, h1, h2, h3, ?_⟩
    linear_combination h
  · rintro ⟨hdet, ha, hd, h1, h2, h3, h⟩
    refine ⟨hdet, ha, hd, h1, h3, h2, ?_⟩
    linear_combination h

/-- Explicit rational inverse local map for Class B₄. -/
noncomputable def classB4Backward (ι : K →+* E) (F₁ F₂ F₃ : RatFunc K)
    (q' : Triple (Matrix (Fin 2) (Fin 2) E)) : Triple (Matrix (Fin 2) (Fin 2) E) :=
  transposeTriple (ClassB4Arb.localMapB4 ι F₁ F₃ F₂ (transposeTriple q'))

/-- This is an explicit conjunction of nonvanishing conditions via B4Domain. -/
def classB4BackwardDomain (ι : K →+* E) (F₁ F₂ F₃ : RatFunc K)
    (q' : Triple (Matrix (Fin 2) (Fin 2) E)) : Prop :=
  ClassB4Arb.B4Domain ι F₁ F₃ F₂ (transposeTriple q')

theorem classB4_backward_spec (ι : K →+* E) (F₁ F₂ F₃ : RatFunc K)
    {q' : Triple (Matrix (Fin 2) (Fin 2) E)} (hD : classB4BackwardDomain ι F₁ F₂ F₃ q') :
    LocalEquation id (classB4Backward ι F₁ F₂ F₃ q') q' ∧
      ClassB4Arb.OnB4 ι F₁ F₂ F₃ (classB4Backward ι F₁ F₂ F₃ q').1 ∧
      ClassB4Arb.OnB4 ι F₁ F₂ F₃ (classB4Backward ι F₁ F₂ F₃ q').2.1 ∧
      ClassB4Arb.OnB4 ι F₁ F₂ F₃ (classB4Backward ι F₁ F₂ F₃ q').2.2 := by
  have hs := ClassB4Arb.solveB4_spec ι F₁ F₃ F₂ hD
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold classB4Backward ClassB4Arb.localMapB4
    simpa only [transposeTriple_involutive] using
      (localEquation_transposeTriple _ _).mpr hs.1
  · exact (classB4_transpose_iff ι F₁ F₃ F₂ _).mpr hs.2.1
  · exact (classB4_transpose_iff ι F₁ F₃ F₂ _).mpr hs.2.2.1
  · exact (classB4_transpose_iff ι F₁ F₃ F₂ _).mpr hs.2.2.2

theorem classB4_backward_iff (ι : K →+* E) (F₁ F₂ F₃ : RatFunc K)
    {q q' : Triple (Matrix (Fin 2) (Fin 2) E)} (hD : classB4BackwardDomain ι F₁ F₂ F₃ q')
    (hu : ClassB4Arb.OnB4 ι F₁ F₂ F₃ q.1)
    (hv : ClassB4Arb.OnB4 ι F₁ F₂ F₃ q.2.1)
    (hw : ClassB4Arb.OnB4 ι F₁ F₂ F₃ q.2.2) :
    LocalEquation id q q' ↔ q = classB4Backward ι F₁ F₂ F₃ q' := by
  rw [← localEquation_transposeTriple q' q]
  have hiff := ClassB4Arb.local_classB4_iff ι F₁ F₃ F₂
    (q := transposeTriple q') hD (q' := transposeTriple q)
    ((classB4_transpose_iff ι F₁ F₂ F₃ _).mpr hu)
    ((classB4_transpose_iff ι F₁ F₂ F₃ _).mpr hv)
    ((classB4_transpose_iff ι F₁ F₂ F₃ _).mpr hw)
  rw [hiff]
  constructor
  · intro h
    have ht := congrArg transposeTriple h
    simpa only [transposeTriple_involutive, classB4Backward] using ht
  · intro h
    rw [h]
    exact transposeTriple_involutive _

/-- Both rational local maps are inverse wherever their displayed domains hold. -/
theorem classB4_backward_forward (ι : K →+* E) (F₁ F₂ F₃ : RatFunc K)
    {q : Triple (Matrix (Fin 2) (Fin 2) E)}
    (hD : ClassB4Arb.B4Domain ι F₁ F₂ F₃ q)
    (hR : classB4BackwardDomain ι F₁ F₂ F₃ (ClassB4Arb.localMapB4 ι F₁ F₂ F₃ q))
    (hu : ClassB4Arb.OnB4 ι F₁ F₂ F₃ q.1)
    (hv : ClassB4Arb.OnB4 ι F₁ F₂ F₃ q.2.1)
    (hw : ClassB4Arb.OnB4 ι F₁ F₂ F₃ q.2.2) :
    classB4Backward ι F₁ F₂ F₃ (ClassB4Arb.localMapB4 ι F₁ F₂ F₃ q) = q :=
  ((classB4_backward_iff ι F₁ F₂ F₃ hR hu hv hw).mp
    (ClassB4Arb.solveB4_spec ι F₁ F₂ F₃ hD).1).symm

theorem classB4_forward_backward (ι : K →+* E) (F₁ F₂ F₃ : RatFunc K)
    {q' : Triple (Matrix (Fin 2) (Fin 2) E)}
    (hR : classB4BackwardDomain ι F₁ F₂ F₃ q')
    (hD : ClassB4Arb.B4Domain ι F₁ F₂ F₃ (classB4Backward ι F₁ F₂ F₃ q'))
    (hu : ClassB4Arb.OnB4 ι F₁ F₂ F₃ q'.1)
    (hv : ClassB4Arb.OnB4 ι F₁ F₂ F₃ q'.2.1)
    (hw : ClassB4Arb.OnB4 ι F₁ F₂ F₃ q'.2.2) :
    ClassB4Arb.localMapB4 ι F₁ F₂ F₃ (classB4Backward ι F₁ F₂ F₃ q') = q' :=
  ((ClassB4Arb.local_classB4_iff ι F₁ F₂ F₃ hD hu hv hw).mp
    (classB4_backward_spec ι F₁ F₂ F₃ hR).1).symm

end ForwardSolvers

/-! ## The reverse Class B₁ scaling system

The transposed Class B₁ equations are linear in the scaling parameters,
rather than their reciprocals. The matrix below records that distinction.
-/

section ReverseB1

variable {K : Type*} [Field K]

/-- Cramer's rule, so the coordinates are explicit determinant quotients. -/
noncomputable def cramerSolution (A : Matrix (Fin 3) (Fin 3) K) (b : Fin 3 → K) : Fin 3 → K :=
  A.det⁻¹ • A.cramer b

theorem cramerSolution_spec (A : Matrix (Fin 3) (Fin 3) K) (b : Fin 3 → K)
    (h : A.det ≠ 0) : A *ᵥ cramerSolution A b = b := by
  rw [cramerSolution, mulVec_smul, mulVec_cramer, smul_smul, inv_mul_cancel₀ h, one_smul]

theorem cramerSolution_unique (A : Matrix (Fin 3) (Fin 3) K) (b x : Fin 3 → K)
    (h : A.det ≠ 0) (hx : A *ᵥ x = b) : x = cramerSolution A b := by
  apply ((Matrix.mulVec_injective_iff_isUnit (A := A)).mpr
    (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h)))
  exact hx.trans (cramerSolution_spec A b h).symm

/-- Coefficient matrix of the reverse Class B₁ system. -/
def b1ReverseA (F : Fin 4 → K → K) (u v w : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 3) (Fin 3) K :=
  !![F 3 (crossRatio u) * u 0 0 * u 1 1, F 2 (crossRatio u) * u 0 1 * u 1 1, 0;
     F 0 (crossRatio v) * v 1 1, 0, F 2 (crossRatio v) * v 0 1 * v 1 1;
     0, F 0 (crossRatio w) * w 1 1, F 1 (crossRatio w) * w 0 1]

def b1ReverseB (F : Fin 4 → K → K) (u v w : Matrix (Fin 2) (Fin 2) K) : Fin 3 → K :=
  ![-(F 0 (crossRatio u) * u 1 1 + F 1 (crossRatio u) * u 0 1),
    -(F 1 (crossRatio v) * v 0 1 + F 3 (crossRatio v) * v 0 0 * v 1 1),
    -(F 2 (crossRatio w) * w 0 1 * w 1 1 + F 3 (crossRatio w) * w 0 0 * w 1 1)]

/-- Exact reduction of the reverse equations to a linear system. -/
theorem b1Reverse_system_iff (F : Fin 4 → K → K)
    (u v w : Matrix (Fin 2) (Fin 2) K) {e₁ e₂ f : K}
    (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0) (hf : f ≠ 0) :
    (b1Equation F (scaleTriple e₁ e₂ f u v w).1.transpose ∧
      b1Equation F (scaleTriple e₁ e₂ f u v w).2.1.transpose ∧
      b1Equation F (scaleTriple e₁ e₂ f u v w).2.2.transpose) ↔
    b1ReverseA F u v w *ᵥ ![e₁, e₂, f] = b1ReverseB F u v w := by
  have hcr := crossRatio_scaleTriple he₁ he₂ hf u v w
  simp only [b1Equation, crossRatio_transpose, hcr.1, hcr.2.1, hcr.2.2]
  simp only [scaleTriple, GaugeClass.dg, Matrix.transpose_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  constructor
  · rintro ⟨hu, hv, hw⟩
    ext i
    fin_cases i <;> simp [b1ReverseA, b1ReverseB, mulVec, dotProduct, Fin.sum_univ_succ]
    · linear_combination (norm := (field_simp; ring)) e₂⁻¹ * hu
    · linear_combination (norm := (field_simp; ring)) (e₁ / f) * hv
    · linear_combination (norm := (field_simp; ring)) (e₂ * f) * hw
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [b1ReverseA, b1ReverseB, mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (norm := (field_simp; ring)) e₂ * h0
    · linear_combination (norm := (field_simp; ring)) (f / e₁) * h1
    · linear_combination (norm := (field_simp; ring)) (e₂ * f)⁻¹ * h2

noncomputable def b1ReverseParameters (F : Fin 4 → K → K)
    (M : Matrix (Fin 3) (Fin 3) K) : Fin 3 → K :=
  cramerSolution (b1ReverseA F (baseU M) (baseV M) (baseW M))
    (b1ReverseB F (baseU M) (baseV M) (baseW M))

/-- The explicit rational reverse map for polynomial/rational coefficient evaluations. -/
noncomputable def classB1Backward (F : Fin 4 → K → K)
    (q' : Triple (Matrix (Fin 2) (Fin 2) K)) : Triple (Matrix (Fin 2) (Fin 2) K) :=
  let M := (ClassB1Arb.fwdProd q').transpose
  let s := b1ReverseParameters F M
  transposeTriple (scaleTriple (s 0) (s 1) (s 2) (baseU M) (baseV M) (baseW M))

/-- All the conditions here are explicit nonvanishing conditions. -/
def classB1BackwardDomain (F : Fin 4 → K → K)
    (q' : Triple (Matrix (Fin 2) (Fin 2) K)) : Prop :=
  let M := (ClassB1Arb.fwdProd q').transpose
  M 0 0 ≠ 0 ∧ M 2 2 ≠ 0 ∧ baseE M ≠ 0 ∧ baseK M ≠ 0 ∧
    (b1ReverseA F (baseU M) (baseV M) (baseW M)).det ≠ 0 ∧
    b1ReverseParameters F M 0 ≠ 0 ∧ b1ReverseParameters F M 1 ≠ 0 ∧
    b1ReverseParameters F M 2 ≠ 0

private theorem transpose_fwd (q : Triple (Matrix (Fin 2) (Fin 2) K)) :
    ClassB1Arb.revProd (transposeTriple q) = (ClassB1Arb.fwdProd q).transpose := by
  simp [ClassB1Arb.revProd, ClassB1Arb.fwdProd, transposeTriple, Matrix.transpose_mul,
    TGL2BirCurve.emb12_transpose, TGL2BirCurve.emb13_transpose,
    TGL2BirCurve.emb23_transpose, Matrix.mul_assoc]

theorem classB1_backward_spec (F : Fin 4 → K → K)
    {q' : Triple (Matrix (Fin 2) (Fin 2) K)} (hD : classB1BackwardDomain F q') :
    LocalEquation id (classB1Backward F q') q' ∧
      b1Equation F (classB1Backward F q').1 ∧ b1Equation F (classB1Backward F q').2.1 ∧
      b1Equation F (classB1Backward F q').2.2 := by
  obtain ⟨h00, h22, hE, hK, hA, h0, h1, h2⟩ := hD
  let M := (ClassB1Arb.fwdProd q').transpose
  let s := b1ReverseParameters F M
  let z := scaleTriple (s 0) (s 1) (s 2) (baseU M) (baseV M) (baseW M)
  have hz : LocalEquation id (transposeTriple q') z := by
    change ClassB1Arb.fwdProd z = ClassB1Arb.revProd (transposeTriple q')
    rw [transpose_fwd]
    change ClassB1Arb.fwdProd z = M
    exact (fwd_scaleTriple h0 h1 h2 _ _ _).trans (base_mul_eq M hE hK)
  have hlin := cramerSolution_spec (b1ReverseA F (baseU M) (baseV M) (baseW M))
    (b1ReverseB F (baseU M) (baseV M) (baseW M)) hA
  have hs : ![s 0, s 1, s 2] = s := by ext i; fin_cases i <;> rfl
  have heqs := (b1Reverse_system_iff F (baseU M) (baseV M) (baseW M)
    (e₁ := s 0) (e₂ := s 1) (f := s 2) h0 h1 h2).mpr
    (by rw [hs]; exact hlin)
  change LocalEquation id (transposeTriple z) q' ∧ b1Equation F z.1.transpose ∧
    b1Equation F z.2.1.transpose ∧ b1Equation F z.2.2.transpose
  refine ⟨?_, heqs.1, heqs.2.1, heqs.2.2⟩
  simpa only [transposeTriple_involutive] using
    (localEquation_transposeTriple z (transposeTriple q')).mpr hz

theorem classB1_backward_iff (F : Fin 4 → K → K)
    {q q' : Triple (Matrix (Fin 2) (Fin 2) K)} (hD : classB1BackwardDomain F q')
    (hu : b1Equation F q.1) (hv : b1Equation F q.2.1) (hw : b1Equation F q.2.2) :
    LocalEquation id q q' ↔ q = classB1Backward F q' := by
  constructor
  · intro hloc
    obtain ⟨h00, h22, hE, hK, hA, h0, h1, h2⟩ := hD
    let M := (ClassB1Arb.fwdProd q').transpose
    have ht : LocalEquation id (transposeTriple q') (transposeTriple q) :=
      (localEquation_transposeTriple q' q).mpr hloc
    have hprod : ClassB1Arb.fwdProd (transposeTriple q) = M := by
      exact ht.trans (transpose_fwd q')
    obtain ⟨e₁, e₂, f, he₁, he₂, hf, heq⟩ :=
      eq_scaleTriple_of_fwd_eq h00 h22 hE hK hprod
    change transposeTriple q = scaleTriple e₁ e₂ f (baseU M) (baseV M) (baseW M) at heq
    have hq : q = transposeTriple (scaleTriple e₁ e₂ f (baseU M) (baseV M) (baseW M)) := by
      simpa only [transposeTriple_involutive] using congrArg transposeTriple heq
    have hsys := (b1Reverse_system_iff F (baseU M) (baseV M) (baseW M) he₁ he₂ hf).mp
      (by simpa only [hq, transposeTriple] using And.intro hu (And.intro hv hw))
    have hs := cramerSolution_unique _ _ _ hA hsys
    have he0 := congrFun hs 0
    have he1 := congrFun hs 1
    have he2 := congrFun hs 2
    change e₁ = b1ReverseParameters F M 0 at he0
    change e₂ = b1ReverseParameters F M 1 at he1
    change f = b1ReverseParameters F M 2 at he2
    change q = transposeTriple (scaleTriple (b1ReverseParameters F M 0)
      (b1ReverseParameters F M 1) (b1ReverseParameters F M 2) (baseU M) (baseV M) (baseW M))
    simpa only [he0, he1, he2] using hq
  · intro hq
    rw [hq]
    exact (classB1_backward_spec F hD).1

/-- A block in the coordinate chart of GL₂ used by the imported solvers. -/
def regularBlock (M : Matrix (Fin 2) (Fin 2) K) : Prop :=
  M.det ≠ 0 ∧ M 0 0 ≠ 0 ∧ M 1 1 ≠ 0

private theorem scaled_base_regular (M : Matrix (Fin 3) (Fin 3) K)
    (h00 : M 0 0 ≠ 0) (h22 : M 2 2 ≠ 0) (hE : baseE M ≠ 0) (hK : baseK M ≠ 0)
    (hd : M.det ≠ 0) (hΔ : baseΔ M ≠ 0) {e₁ e₂ f : K}
    (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0) (hf : f ≠ 0) :
    regularBlock (scaleTriple e₁ e₂ f (baseU M) (baseV M) (baseW M)).1 ∧
    regularBlock (scaleTriple e₁ e₂ f (baseU M) (baseV M) (baseW M)).2.1 ∧
    regularBlock (scaleTriple e₁ e₂ f (baseU M) (baseV M) (baseW M)).2.2 := by
  have hdt := det_scaleTriple e₁ e₂ f (baseU M) (baseV M) (baseW M)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [hdt.1, det_baseU M hE]
    exact mul_ne_zero (mul_ne_zero he₁ he₂) hK
  · simpa [scaleTriple, baseU, GaugeClass.dg, Matrix.mul_apply, Fin.sum_univ_two] using
      mul_ne_zero h00 he₁
  · simpa [scaleTriple, baseU, GaugeClass.dg, Matrix.mul_apply, Fin.sum_univ_two] using
      mul_ne_zero (div_ne_zero (mul_ne_zero hK hΔ) hE) he₂
  · rw [hdt.2.1, det_baseV M hE]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero he₁) hf) (div_ne_zero hd hE)
  · simp [scaleTriple, baseV, GaugeClass.dg, he₁]
  · simp [scaleTriple, baseV, GaugeClass.dg, hf]
  · rw [hdt.2.2, det_baseW M hK]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero he₂) (inv_ne_zero hf)) (div_ne_zero hE hK)
  · simp [scaleTriple, baseW, GaugeClass.dg, he₂]
  · simpa [scaleTriple, baseW, GaugeClass.dg, Matrix.mul_apply, Fin.sum_univ_two] using
      mul_ne_zero (inv_ne_zero hf) h22

/-- Reverse Class B₁ outputs lie in GL₂ on two additional nonvanishing conditions. -/
theorem classB1_backward_regular (F : Fin 4 → K → K)
    {q' : Triple (Matrix (Fin 2) (Fin 2) K)} (hD : classB1BackwardDomain F q')
    (hd : (ClassB1Arb.fwdProd q').det ≠ 0)
    (hΔ : baseΔ (ClassB1Arb.fwdProd q').transpose ≠ 0) :
    regularBlock (classB1Backward F q').1 ∧ regularBlock (classB1Backward F q').2.1 ∧
      regularBlock (classB1Backward F q').2.2 := by
  obtain ⟨h00, h22, hE, hK, hA, h0, h1, h2⟩ := hD
  have h := scaled_base_regular (ClassB1Arb.fwdProd q').transpose
    h00 h22 hE hK (by simpa only [Matrix.det_transpose] using hd) hΔ h0 h1 h2
  simpa only [classB1Backward, transposeTriple, regularBlock, Matrix.det_transpose,
    Matrix.transpose_apply] using h

/-- Coefficient evaluations are defined on all three reverse base blocks. -/
def b1ReverseCoefficientsDefined (ι : K →+* K) (G : Fin 4 → RatFunc K)
    (q' : Triple (Matrix (Fin 2) (Fin 2) K)) : Prop :=
  let M := (ClassB1Arb.fwdProd q').transpose
  ∀ i, (G i).denom.eval₂ ι (crossRatio (baseU M)) ≠ 0 ∧
    (G i).denom.eval₂ ι (crossRatio (baseV M)) ≠ 0 ∧
    (G i).denom.eval₂ ι (crossRatio (baseW M)) ≠ 0

/-- Reverse existence on the same rational-function hypersurface as OnB1. -/
theorem classB1_backward_rational_spec (ι : K →+* K) (F₀ F₁ F₂ F₃ : RatFunc K)
    {q' : Triple (Matrix (Fin 2) (Fin 2) K)}
    (hD : classB1BackwardDomain (rationalB1Coefficients ι F₀ F₁ F₂ F₃) q')
    (hd : (ClassB1Arb.fwdProd q').det ≠ 0)
    (hΔ : baseΔ (ClassB1Arb.fwdProd q').transpose ≠ 0)
    (hF : b1ReverseCoefficientsDefined ι ![F₀, F₁, F₂, F₃] q') :
    let q := classB1Backward (rationalB1Coefficients ι F₀ F₁ F₂ F₃) q'
    LocalEquation id q q' ∧ ClassB1Arb.OnB1 ι F₀ F₁ F₂ F₃ q.1 ∧
      ClassB1Arb.OnB1 ι F₀ F₁ F₂ F₃ q.2.1 ∧ ClassB1Arb.OnB1 ι F₀ F₁ F₂ F₃ q.2.2 := by
  have hs := classB1_backward_spec _ hD
  have hr := classB1_backward_regular _ hD hd hΔ
  obtain ⟨h00, h22, hE, hK, hA, h0, h1, h2⟩ := hD
  let M := (ClassB1Arb.fwdProd q').transpose
  let z := scaleTriple (b1ReverseParameters (rationalB1Coefficients ι F₀ F₁ F₂ F₃) M 0)
    (b1ReverseParameters (rationalB1Coefficients ι F₀ F₁ F₂ F₃) M 1)
    (b1ReverseParameters (rationalB1Coefficients ι F₀ F₁ F₂ F₃) M 2)
    (baseU M) (baseV M) (baseW M)
  have hcr := crossRatio_scaleTriple h0 h1 h2 (baseU M) (baseV M) (baseW M)
  have hc0 : crossRatio (classB1Backward (rationalB1Coefficients ι F₀ F₁ F₂ F₃) q').1 =
      crossRatio (baseU M) := (crossRatio_transpose z.1).trans hcr.1
  have hc1 : crossRatio (classB1Backward (rationalB1Coefficients ι F₀ F₁ F₂ F₃) q').2.1 =
      crossRatio (baseV M) := (crossRatio_transpose z.2.1).trans hcr.2.1
  have hc2 : crossRatio (classB1Backward (rationalB1Coefficients ι F₀ F₁ F₂ F₃) q').2.2 =
      crossRatio (baseW M) := (crossRatio_transpose z.2.2).trans hcr.2.2
  refine ⟨hs.1, ?_, ?_, ?_⟩
  · refine ⟨hr.1.1, hr.1.2.1, hr.1.2.2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hc0]
      exact (hF 0).1
    · rw [hc0]
      exact (hF 1).1
    · rw [hc0]
      exact (hF 2).1
    · rw [hc0]
      exact (hF 3).1
    · exact (rationalB1_equation ι F₀ F₁ F₂ F₃ _).mp hs.2.1
  · refine ⟨hr.2.1.1, hr.2.1.2.1, hr.2.1.2.2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hc1]
      exact (hF 0).2.1
    · rw [hc1]
      exact (hF 1).2.1
    · rw [hc1]
      exact (hF 2).2.1
    · rw [hc1]
      exact (hF 3).2.1
    · exact (rationalB1_equation ι F₀ F₁ F₂ F₃ _).mp hs.2.2.1
  · refine ⟨hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hc2]
      exact (hF 0).2.2
    · rw [hc2]
      exact (hF 1).2.2
    · rw [hc2]
      exact (hF 2).2.2
    · rw [hc2]
      exact (hF 3).2.2
    · exact (rationalB1_equation ι F₀ F₁ F₂ F₃ _).mp hs.2.2.2

/-- The reverse formula is an actual inverse of the existing forward map on the displayed domains. -/
theorem classB1_backward_forward (ι : K →+* K) (F₀ F₁ F₂ F₃ : RatFunc K)
    {q : Triple (Matrix (Fin 2) (Fin 2) K)}
    (hD : ClassB1Arb.B1Domain ι F₀ F₁ F₂ F₃ q)
    (hR : classB1BackwardDomain (rationalB1Coefficients ι F₀ F₁ F₂ F₃)
      (ClassB1Arb.localMapB1 ι F₀ F₁ F₂ F₃ q))
    (hu : ClassB1Arb.OnB1 ι F₀ F₁ F₂ F₃ q.1)
    (hv : ClassB1Arb.OnB1 ι F₀ F₁ F₂ F₃ q.2.1)
    (hw : ClassB1Arb.OnB1 ι F₀ F₁ F₂ F₃ q.2.2) :
    classB1Backward (rationalB1Coefficients ι F₀ F₁ F₂ F₃)
      (ClassB1Arb.localMapB1 ι F₀ F₁ F₂ F₃ q) = q := by
  apply Eq.symm
  apply (classB1_backward_iff _ hR ?_ ?_ ?_).mp (ClassB1Arb.solveB1_spec ι F₀ F₁ F₂ F₃ hD).1
  · exact (rationalB1_equation ι F₀ F₁ F₂ F₃ _).mpr hu.2.2.2.2.2.2.2
  · exact (rationalB1_equation ι F₀ F₁ F₂ F₃ _).mpr hv.2.2.2.2.2.2.2
  · exact (rationalB1_equation ι F₀ F₁ F₂ F₃ _).mpr hw.2.2.2.2.2.2.2

theorem classB1_forward_backward (ι : K →+* K) (F₀ F₁ F₂ F₃ : RatFunc K)
    {q' : Triple (Matrix (Fin 2) (Fin 2) K)}
    (hR : classB1BackwardDomain (rationalB1Coefficients ι F₀ F₁ F₂ F₃) q')
    (hD : ClassB1Arb.B1Domain ι F₀ F₁ F₂ F₃
      (classB1Backward (rationalB1Coefficients ι F₀ F₁ F₂ F₃) q'))
    (hu : ClassB1Arb.OnB1 ι F₀ F₁ F₂ F₃ q'.1)
    (hv : ClassB1Arb.OnB1 ι F₀ F₁ F₂ F₃ q'.2.1)
    (hw : ClassB1Arb.OnB1 ι F₀ F₁ F₂ F₃ q'.2.2) :
    ClassB1Arb.localMapB1 ι F₀ F₁ F₂ F₃
      (classB1Backward (rationalB1Coefficients ι F₀ F₁ F₂ F₃) q') = q' :=
  ((ClassB1Arb.local_classB1_iff ι F₀ F₁ F₂ F₃ hD hu hv hw).mp
    (classB1_backward_spec _ hR).1).symm

end ReverseB1

/-! ## A limitation of the five-orbit claim with the specified symmetries

The multiaffine polynomial `bd + bcd + abd + ad + bc` is Class B₁ after
Laurent multiplication by `1/b`: its coefficients are `(1,1+rho⁻¹,1,1)`.
Its support is not equivalent to any of the five displayed full supports
under transpose, J-conjugation and lattice translations. Negating every
exponent, followed by translation and the composition of T and J, removes this
obstruction, but exponent negation is an additional symmetry.
-/

def multiaffineCounterSupport : Finset L4 :=
  {![0, 1, 0, 1], ![0, 1, 1, 1], ![1, 1, 0, 1],
    ![1, 0, 0, 1], ![0, 1, 1, 0]}

/-- The five full supports in the order of the paper's three-fold paragraph. -/
def fiveSupports : Fin 5 → Finset L4
  | 0 => classB4Vertices
  | 1 => {![1, 0, 0, 1], ![0, 1, 1, 0], ![0, 1, 0, 1], ![0, 0, 1, 1]}
  | 2 => {![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 0, 1, 1], ![0, 1, 1, 0]}
  | 3 => classB1Vertices
  | 4 => {![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 0, 1, 1],
      ![1, 0, 0, 1], ![0, 1, 1, 0]}

/-- All products of the two commuting involutions T and J. -/
def exponentSymmetry : Fin 4 → L4 → L4
  | 0 => id
  | 1 => transposeExponent
  | 2 => conjugateJExponent
  | 3 => swapAD

theorem exponentSymmetry_involutive (r : Fin 4) :
    Function.Involutive (exponentSymmetry r) := by
  intro x
  fin_cases r <;> ext i <;> fin_cases i <;> rfl

theorem counterSupport_multiaffine :
    ∀ x ∈ multiaffineCounterSupport, ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
  decide

/-- The counterexample has all four required quotient support points. -/
theorem counterSupport_quotient :
    multiaffineCounterSupport.image (fun x => piB (x - ![0, 1, 0, 0])) = bVertices 0 := by
  decide

/-- No product of T and J, followed by any Laurent translation, reaches
any of the five full supports. This disproves that precise orbit claim. -/
theorem five_orbits_obstruction (r : Fin 4) (t : L4) (j : Fin 5) :
    multiaffineCounterSupport.image (fun x => exponentSymmetry r x + t) ≠ fiveSupports j := by
  intro h
  have hinj : Function.Injective (fun x => exponentSymmetry r x + t) := by
    intro x y hxy
    exact (exponentSymmetry_involutive r).injective (add_right_cancel hxy)
  have hcard := congrArg Finset.card h
  rw [Finset.card_image_of_injective _ hinj] at hcard
  have hj : j = 4 := by
    fin_cases j <;>
      simp_all [multiaffineCounterSupport, fiveSupports, classB1Vertices,
        classB4Vertices]
  subst j
  have hs := congrArg (fun N : Finset L4 => ∑ x ∈ N, x 1) h
  rw [Finset.sum_image (fun x _ y _ hxy => hinj hxy)] at hs
  fin_cases r <;>
    norm_num [multiaffineCounterSupport, fiveSupports, exponentSymmetry,
      transposeExponent, conjugateJExponent, swapAD, Finset.sum_insert] at hs <;> omega

/-- Allowing some displayed coefficients to vanish does not remove the obstruction. -/
theorem five_orbits_subsupport_obstruction (r : Fin 4) (t : L4) (j : Fin 5) :
    ¬ multiaffineCounterSupport.image (fun x => exponentSymmetry r x + t) ⊆ fiveSupports j := by
  intro hsub
  have hinj : Function.Injective (fun x => exponentSymmetry r x + t) := by
    intro x y hxy
    exact (exponentSymmetry_involutive r).injective (add_right_cancel hxy)
  have hsize : (fiveSupports j).card ≤
      (multiaffineCounterSupport.image (fun x => exponentSymmetry r x + t)).card := by
    rw [Finset.card_image_of_injective _ hinj]
    fin_cases j <;> decide
  exact five_orbits_obstruction r t j (Finset.eq_of_subset_of_card_le hsub hsize)

/-- The obstructing coefficient 1+rho⁻¹ is a nonzero rational function over every field. -/
theorem counterCoefficient_nonzero {K : Type*} [Field K] :
    (1 + (RatFunc.X : RatFunc K)⁻¹) ≠ 0 := by
  intro h
  have hx : (RatFunc.X : RatFunc K) + 1 = 0 := by
    have hm := congrArg (fun r : RatFunc K => r * RatFunc.X) h
    simpa [add_mul, RatFunc.X_ne_zero] using hm
  have hp : (Polynomial.X + 1 : Polynomial K) ≠ 0 := by
    intro hh
    have hc := congrArg (fun p : Polynomial K => p.coeff 1) hh
    simp [Polynomial.coeff_one] at hc
  exact (RatFunc.algebraMap_ne_zero hp) (by simpa using hx)

/-- Exponent negation is precisely an extra combinatorial operation that handles this example.
No invariance of the local equation under this additional operation is asserted. -/
theorem counterSupport_negation :
    multiaffineCounterSupport.image (fun x => swapAD (-x + ![1, 1, 1, 1])) = fiveSupports 4 := by
  decide

/-- The polynomial identity placing the obstruction in Class B₁.
It holds on the coordinate torus over any field. -/
theorem counterSupport_classB1_identity {K : Type*} [Field K]
    {a b c d : K} (hb : b ≠ 0) (hc : c ≠ 0) :
    b * d + b * c * d + a * b * d + a * d + b * c =
      b * (d + (1 + (b * c / (a * d))⁻¹) * c + c * d + a * d) := by
  field_simp
  ring

end IntegrableSystems.Simplex.TetrahedronQuotient4D
