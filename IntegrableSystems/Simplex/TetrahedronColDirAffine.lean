module

public import Mathlib

/-!
# Column directions and affine transport

This file uses the convention of equation (matrix-local) in
`docs/paper/tetrahedron-refactorization.tex`: outputs occur in the forward product,
inputs in the reverse product. The column-direction map is `(c/a, b/d)`.
In particular, the determinant occurs in the transport multiplier, not in the
definition of the second column direction. The domain of affine *equivalences*
requires both input blocks to have nonzero diagonal entries.

Only elementary transport and affine geometry are treated here. Normalization,
étale covering theory and the implication from unique outputs to birationality
of the column-direction map are separate obligations of the paper.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TetrahedronColDir

variable {K : Type*} [Field K]

abbrev Plane (K : Type*) := K × K
abbrev PlanePolynomial (K : Type*) [CommSemiring K] := MvPolynomial (Fin 2) K

/-- The two coordinate functions of the affine plane. -/
def planeCoordinates (p : Plane K) : Fin 2 → K := ![p.1, p.2]

/-- Evaluation in the two affine coordinates. -/
def planeEval (f : PlanePolynomial K) (p : Plane K) : K :=
  MvPolynomial.eval (planeCoordinates p) f

/-- Independence determinant of two translation vectors. -/
def planeDet (v w : Plane K) : K := v.1 * w.2 - v.2 * w.1

/-- An explicit algebraic closedness predicate: a common polynomial zero set. -/
def IsPolynomialClosed (Z : Set (Plane K)) : Prop :=
  ∃ S : Set (PlanePolynomial K), ∀ p, p ∈ Z ↔ ∀ f ∈ S, planeEval f p = 0

/-- Pull a polynomial back along `(a,b) ↦ p + a • v + b • w`. -/
def gridPullback (p v w : Plane K) (f : PlanePolynomial K) : PlanePolynomial K :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun i => MvPolynomial.C (planeCoordinates p i) +
      MvPolynomial.C (planeCoordinates v i) * MvPolynomial.X 0 +
      MvPolynomial.C (planeCoordinates w i) * MvPolynomial.X 1) f

@[simp] theorem planeEval_gridPullback (p v w : Plane K) (f : PlanePolynomial K)
    (a b : K) :
    planeEval (gridPullback p v w f) (a,b) = planeEval f (p + a • v + b • w) := by
  unfold planeEval gridPullback MvPolynomial.eval
  change MvPolynomial.eval₂ (RingHom.id K) _ (MvPolynomial.eval₂ MvPolynomial.C _ f) =
    MvPolynomial.eval₂ (RingHom.id K) _ f
  rw [← MvPolynomial.eval₂_assoc]
  congr 1
  funext i
  fin_cases i <;> simp [planeCoordinates, mul_comm]

theorem polynomial_eq_zero_of_nat_coordinates [CharZero K] (f : PlanePolynomial K)
    (h : ∀ m n : ℕ, planeEval f ((m : K), (n : K)) = 0) : f = 0 := by
  apply MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → K))
    (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
  intro x hx
  obtain ⟨m, hm⟩ := hx 0 (Set.mem_univ _)
  obtain ⟨n, hn⟩ := hx 1 (Set.mem_univ _)
  have he : x = planeCoordinates ((m : K), (n : K)) := by
    funext i
    fin_cases i <;> simp_all [planeCoordinates]
  simpa [he, planeEval] using h m n

/-- Two independent translation parameters reach every point of the plane. -/
theorem exists_grid_coordinates (p v w z : Plane K) (hvw : planeDet v w ≠ 0) :
    ∃ a b : K, p + a • v + b • w = z := by
  refine ⟨((z.1 - p.1) * w.2 - (z.2 - p.2) * w.1) / planeDet v w,
    (v.1 * (z.2 - p.2) - v.2 * (z.1 - p.1)) / planeDet v w, ?_⟩
  apply Prod.ext <;> dsimp <;> field_simp [hvw] <;> unfold planeDet <;> ring

/-- A polynomial vanishing on a natural grid with independent directions is zero. -/
theorem polynomial_eq_zero_of_nat_grid [CharZero K] (f : PlanePolynomial K)
    (p v w : Plane K) (hvw : planeDet v w ≠ 0)
    (h : ∀ m n : ℕ, planeEval f (p + (m : K) • v + (n : K) • w) = 0) :
    f = 0 := by
  have hpull : gridPullback p v w f = 0 :=
    polynomial_eq_zero_of_nat_coordinates _ (by simpa using h)
  apply MvPolynomial.funext
  intro x
  obtain ⟨a,b,hab⟩ := exists_grid_coordinates p v w (x 0, x 1) hvw
  have hz := planeEval_gridPullback p v w f a b
  rw [hpull, hab] at hz
  have he : planeCoordinates (x 0, x 1) = x := by
    funext i
    fin_cases i <;> rfl
  simpa [planeEval, he] using hz.symm

/-- A polynomial vanishing on an affine box with infinite sides is zero. -/
theorem polynomial_eq_zero_of_grid_box [Infinite K] (f : PlanePolynomial K)
    (p v w : Plane K) (hvw : planeDet v w ≠ 0) (A B : Set K)
    (hA : A.Infinite) (hB : B.Infinite)
    (h : ∀ a ∈ A, ∀ b ∈ B, planeEval f (p + a • v + b • w) = 0) : f = 0 := by
  have hpull : gridPullback p v w f = 0 := by
    apply MvPolynomial.funext_set (fun i : Fin 2 => if i = 0 then A else B)
    · intro i
      fin_cases i <;> simp [hA, hB]
    · intro x hx
      have hxA : x 0 ∈ A := by simpa using hx 0 (Set.mem_univ _)
      have hxB : x 1 ∈ B := by simpa using hx 1 (Set.mem_univ _)
      have he : planeCoordinates (x 0, x 1) = x := by
        funext i
        fin_cases i <;> rfl
      have hz := planeEval_gridPullback p v w f (x 0) (x 1)
      rw [h _ hxA _ hxB] at hz
      simpa [planeEval, he] using hz
  apply MvPolynomial.funext
  intro x
  obtain ⟨a,b,hab⟩ := exists_grid_coordinates p v w (x 0, x 1) hvw
  have hz := planeEval_gridPullback p v w f a b
  rw [hpull, hab] at hz
  have he : planeCoordinates (x 0, x 1) = x := by
    funext i
    fin_cases i <;> rfl
  simpa [planeEval, he] using hz.symm

/-- Forward stability under one translation gives every natural iterate. -/
theorem mem_nat_translate {Z : Set (Plane K)} {v p : Plane K}
    (hv : ∀ q ∈ Z, q + v ∈ Z) (hp : p ∈ Z) (n : ℕ) :
    p + (n : K) • v ∈ Z := by
  induction n with
  | zero => simpa using hp
  | succ n ih => simpa [Nat.cast_add, add_smul, add_assoc] using hv _ ih

/-- In characteristic zero, stability under one translation of a polynomial
closed set implies stability under all scalar multiples of that translation. -/
theorem scalar_translation_of_translation [CharZero K] {Z : Set (Plane K)}
    (hZ : IsPolynomialClosed Z) (v : Plane K) (hv : ∀ p ∈ Z, p + v ∈ Z) :
    ∀ t : K, ∀ p ∈ Z, p + t • v ∈ Z := by
  obtain ⟨S,hS⟩ := hZ
  intro t p hp
  apply (hS _).mpr
  intro f hf
  have hpull : gridPullback p v 0 f = 0 := by
    apply polynomial_eq_zero_of_nat_coordinates
    intro m n
    rw [planeEval_gridPullback]
    simpa using (hS _).mp (mem_nat_translate hv hp m) f hf
  have hz := planeEval_gridPullback p v 0 f t 0
  rw [hpull] at hz
  simpa [planeEval] using hz.symm

/-- A nonempty polynomial closed subset stable under two independent translations
is the whole plane. Forward stability suffices. -/
theorem eq_univ_of_two_translations [CharZero K] {Z : Set (Plane K)}
    (hZ : IsPolynomialClosed Z) (hne : Z.Nonempty) (v w : Plane K)
    (hvw : planeDet v w ≠ 0)
    (hv : ∀ p ∈ Z, p + v ∈ Z) (hw : ∀ p ∈ Z, p + w ∈ Z) : Z = Set.univ := by
  obtain ⟨S,hS⟩ := hZ
  obtain ⟨p,hp⟩ := hne
  apply Set.eq_univ_of_forall
  intro q
  apply (hS q).mpr
  intro f hf
  have hfzero : f = 0 := polynomial_eq_zero_of_nat_grid f p v w hvw (by
    intro m n
    exact (hS _).mp (mem_nat_translate hw (mem_nat_translate hv hp m) n) f hf)
  simp [hfzero, planeEval]

/-- A proper polynomial closed set cannot contain a point and be forward stable
under two independent translations. -/
theorem not_two_translations [CharZero K] {Z : Set (Plane K)}
    (hZ : IsPolynomialClosed Z) (hne : Z.Nonempty) (hproper : Z ≠ Set.univ)
    (v w : Plane K) (hvw : planeDet v w ≠ 0) :
    ¬ ((∀ p ∈ Z, p + v ∈ Z) ∧ (∀ p ∈ Z, p + w ∈ Z)) := by
  rintro ⟨hv,hw⟩
  exact hproper (eq_univ_of_two_translations hZ hne v w hvw hv hw)

/-- The coordinate transverse to direction `(1, lam)`. -/
def transverseCoordinate (lam : K) (p : Plane K) : K := p.2 - lam * p.1

/-- An affine line parallel to `(1, lam)`. -/
def parallelLine (lam c : K) : Set (Plane K) := {p | transverseCoordinate lam p = c}

/-- Scalar translation invariance fills every line through an existing point. -/
theorem mem_of_transverseCoordinate_eq {Z : Set (Plane K)} {lam : K}
    (htrans : ∀ t : K, ∀ p ∈ Z, p + t • (1, lam) ∈ Z)
    {p q : Plane K} (hq : q ∈ Z)
    (hcoord : transverseCoordinate lam p = transverseCoordinate lam q) : p ∈ Z := by
  have heq : q + (p.1 - q.1) • (1, lam) = p := by
    apply Prod.ext
    · dsimp
      ring
    · dsimp
      dsimp [transverseCoordinate] at hcoord
      linear_combination -hcoord
  exact heq ▸ htrans (p.1 - q.1) q hq

/-- Every invariant set is the union of the parallel lines it meets. -/
theorem mem_iff_transverse_image {Z : Set (Plane K)} {lam : K}
    (htrans : ∀ t : K, ∀ p ∈ Z, p + t • (1, lam) ∈ Z) (p : Plane K) :
    p ∈ Z ↔ transverseCoordinate lam p ∈ transverseCoordinate lam '' Z := by
  constructor
  · intro hp
    exact ⟨p, hp, rfl⟩
  · rintro ⟨q,hq,hqp⟩
    exact mem_of_transverseCoordinate_eq htrans hq hqp.symm

/-- A proper polynomial closed set invariant in direction `(1, lam)` meets
only finitely many parallel lines. Algebraic closedness is unnecessary. -/
theorem finite_transverse_image [Infinite K] {Z : Set (Plane K)}
    (hZ : IsPolynomialClosed Z) (hproper : Z ≠ Set.univ) (lam : K)
    (htrans : ∀ t : K, ∀ p ∈ Z, p + t • (1, lam) ∈ Z) :
    (transverseCoordinate lam '' Z).Finite := by
  by_contra hinfinite
  obtain ⟨S,hS⟩ := hZ
  apply hproper
  apply Set.eq_univ_of_forall
  intro p
  apply (hS p).mpr
  intro f hf
  have hfzero : f = 0 := by
    apply polynomial_eq_zero_of_grid_box f 0 (1,lam) (0,1) (by simp [planeDet])
      Set.univ (transverseCoordinate lam '' Z) Set.infinite_univ hinfinite
    intro a _ b hb
    apply (hS _).mp ?_ f hf
    apply (mem_iff_transverse_image htrans _).mpr
    simpa [transverseCoordinate, mul_comm] using hb
  simp [hfzero, planeEval]

/-- A proper polynomial closed set invariant under all scalar translations in
direction `(1, lam)` is a finite union of lines parallel to that direction. -/
theorem eq_finite_union_parallel_lines [Infinite K] {Z : Set (Plane K)}
    (hZ : IsPolynomialClosed Z) (hproper : Z ≠ Set.univ) (lam : K)
    (htrans : ∀ t : K, ∀ p ∈ Z, p + t • (1, lam) ∈ Z) :
    ∃ B : Set K, B.Finite ∧ Z = ⋃ c ∈ B, parallelLine lam c := by
  refine ⟨transverseCoordinate lam '' Z,
    finite_transverse_image hZ hproper lam htrans, ?_⟩
  ext p
  simpa [parallelLine] using mem_iff_transverse_image htrans p

/-- In characteristic zero, one forward translation already forces a proper
polynomial closed set to be a finite union of parallel affine lines. -/
theorem eq_finite_union_parallel_lines_of_translation [CharZero K]
    {Z : Set (Plane K)} (hZ : IsPolynomialClosed Z) (hproper : Z ≠ Set.univ)
    (lam : K) (htrans : ∀ p ∈ Z, p + (1, lam) ∈ Z) :
    ∃ B : Set K, B.Finite ∧ Z = ⋃ c ∈ B, parallelLine lam c :=
  eq_finite_union_parallel_lines hZ hproper lam
    (scalar_translation_of_translation hZ (1, lam) htrans)

/-- A diagonal affine map carrying a nonempty union of parallel lines into
itself must have equal diagonal factors if the slope is nonzero and only
finitely many transverse coordinates occur. Invertibility is unnecessary. -/
theorem diagonal_factors_eq_of_finite_transverse_image [Infinite K]
    {Z : Set (Plane K)} (hne : Z.Nonempty) (lam : K) (hlam : lam ≠ 0)
    (hfinite : (transverseCoordinate lam '' Z).Finite)
    (htrans : ∀ r : K, ∀ p ∈ Z, p + r • (1, lam) ∈ Z)
    (s t u v : K)
    (hmap : ∀ p ∈ Z, (s * p.1 + u, t * p.2 + v) ∈ Z) : s = t := by
  by_contra hne_st
  obtain ⟨p,hp⟩ := hne
  let F : K → K := fun r => transverseCoordinate lam
    (s * (p.1 + r) + u, t * (p.2 + r * lam) + v)
  have hinj : Function.Injective F := by
    intro a b hab
    have hcoef : (t - s) * lam ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (Ne.symm hne_st)) hlam
    have heq : ((t - s) * lam) * (a - b) = 0 := by
      dsimp [F, transverseCoordinate] at hab
      linear_combination hab
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hcoef)
  have hsubset : Set.range F ⊆ transverseCoordinate lam '' Z := by
    rintro _ ⟨r,rfl⟩
    refine ⟨(s * (p.1 + r) + u, t * (p.2 + r * lam) + v), ?_, rfl⟩
    simpa using hmap _ (htrans r p hp)
  exact (Set.infinite_range_of_injective hinj) (hfinite.subset hsubset)

/-- A diagonal affine map preserving a nonempty proper polynomial closed set
that contains every scalar translate along a nonzero finite slope has equal
diagonal factors. -/
theorem diagonal_factors_eq_of_closed_translation [Infinite K]
    {Z : Set (Plane K)} (hZ : IsPolynomialClosed Z) (hne : Z.Nonempty)
    (hproper : Z ≠ Set.univ) (lam : K) (hlam : lam ≠ 0)
    (htrans : ∀ r : K, ∀ p ∈ Z, p + r • (1, lam) ∈ Z)
    (s t u v : K)
    (hmap : ∀ p ∈ Z, (s * p.1 + u, t * p.2 + v) ∈ Z) : s = t :=
  diagonal_factors_eq_of_finite_transverse_image hne lam hlam
    (finite_transverse_image hZ hproper lam htrans) htrans s t u v hmap

/-- A two by two block, without any implicit nonvanishing hypotheses. -/
abbrev Mat₂ (K : Type*) := Matrix (Fin 2) (Fin 2) K

abbrev a (M : Mat₂ K) : K := M 0 0
abbrev b (M : Mat₂ K) : K := M 0 1
abbrev c (M : Mat₂ K) : K := M 1 0
abbrev d (M : Mat₂ K) : K := M 1 1

/-- The column-direction map, regular wherever `a * d ≠ 0`. -/
def gamma (M : Mat₂ K) : K × K := (c M / a M, b M / d M)

def emb12 (M : Mat₂ K) : Matrix (Fin 3) (Fin 3) K :=
  !![a M, b M, 0; c M, d M, 0; 0, 0, 1]

def emb13 (M : Mat₂ K) : Matrix (Fin 3) (Fin 3) K :=
  !![a M, 0, b M; 0, 1, 0; c M, 0, d M]

def emb23 (M : Mat₂ K) : Matrix (Fin 3) (Fin 3) K :=
  !![1, 0, 0; 0, a M, b M; 0, c M, d M]

/-- The local equation with the paper's ordering of inputs and outputs. -/
def LocalEquation (x y z u v w : Mat₂ K) : Prop :=
  emb12 u * emb13 v * emb23 w = emb23 z * emb13 y * emb12 x

/-- First cleared transport identity; it requires no denominators. -/
theorem cleared_eta {x y z u v w : Mat₂ K} (h : LocalEquation x y z u v w) :
    c u * (a x * a y) = a u * (a x * b z * c y + a z * c x) := by
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 1) 0
  simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at h0 h1
  linear_combination (-c u) * h0 + a u * h1

/-- Second cleared transport identity, obtained from two minors. -/
theorem cleared_sigma {x y z u v w : Mat₂ K} (h : LocalEquation x y z u v w) :
    b u * (d x * d y * z.det) =
      d u * (b x * a y * d y * d z - b x * b y * c y * d z - d x * b y * c z) := by
  set L := emb12 u * emb13 v * emb23 w with hL
  set R := emb23 z * emb13 y * emb12 x with hR
  have m1 : L 1 1 * L 2 2 - L 1 2 * L 2 1 = d u * d v * w.det := by
    simp [hL, emb12, emb13, emb23,
      Matrix.det_fin_two]
    ring
  have m2 : L 0 1 * L 2 2 - L 0 2 * L 2 1 = b u * d v * w.det := by
    simp [hL, emb12, emb13, emb23,
      Matrix.det_fin_two]
    ring
  have n1 : R 1 1 * R 2 2 - R 1 2 * R 2 1 = d x * d y * z.det := by
    simp [hR, emb12, emb13, emb23,
      Matrix.det_fin_two]
    ring
  have n2 : R 0 1 * R 2 2 - R 0 2 * R 2 1 =
      b x * a y * d y * d z - b x * b y * c y * d z - d x * b y * c z := by
    simp [hR, emb12, emb13, emb23]
    ring
  change L = R at h
  rw [h] at m1 m2
  linear_combination (-b u) * n1 + b u * m1 + d u * n2 - d u * m2

/-- An invertible first output has nonzero diagonal entries on the input chart. -/
theorem output_diagonal_ne_zero {x y z u v w : Mat₂ K}
    (h : LocalEquation x y z u v w) (hu : u.det ≠ 0) (hz : z.det ≠ 0)
    (hin : a x * a y * d x * d y ≠ 0) : a u ≠ 0 ∧ d u ≠ 0 := by
  have ha : a x * a y ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hin).1).1
  have hd : d x * d y * z.det ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hin).1).2
      (mul_ne_zero_iff.mp hin).2) hz
  constructor
  · intro hau
    have hcu : c u = 0 := (mul_eq_zero.mp (by simpa [hau] using cleared_eta h)).resolve_right ha
    exact hu (by simp [Matrix.det_fin_two, hau, hcu])
  · intro hdu
    have hbu : b u = 0 := (mul_eq_zero.mp (by simpa [hdu] using cleared_sigma h)).resolve_right hd
    exact hu (by simp [Matrix.det_fin_two, hdu, hbu])

/-- Repaired domain for invertible affine transport (both diagonals nonzero). -/
def TransportDomain (y z : Mat₂ K) : Prop := a y * d y * a z * d z ≠ 0

/-- Diagonal linear multipliers. -/
def multipliers (y z : Mat₂ K) : K × K :=
  (a z / a y, d z * y.det / (d y * z.det))

/-- Translation vector in the affine transport. -/
def offset (y z : Mat₂ K) : K × K :=
  (b z * c y / a y, -(b y * c z / (d y * z.det)))

/-- The affine transport, defined as a function even outside its invertible domain. -/
def transport (y z : Mat₂ K) (p : K × K) : K × K :=
  ((multipliers y z).1 * p.1 + (offset y z).1,
    (multipliers y z).2 * p.2 + (offset y z).2)

theorem transportDomain_iff (y z : Mat₂ K) :
    TransportDomain y z ↔ a y ≠ 0 ∧ d y ≠ 0 ∧ a z ≠ 0 ∧ d z ≠ 0 := by
  simp [TransportDomain, and_assoc]

theorem multipliers_ne_zero {y z : Mat₂ K} (h : TransportDomain y z)
    (hy : y.det ≠ 0) (hz : z.det ≠ 0) :
    (multipliers y z).1 ≠ 0 ∧ (multipliers y z).2 ≠ 0 := by
  obtain ⟨hay, hdy, haz, hdz⟩ := (transportDomain_iff y z).mp h
  exact ⟨div_ne_zero haz hay, div_ne_zero (mul_ne_zero hdz hy) (mul_ne_zero hdy hz)⟩

/-- A diagonal linear equivalence, with its explicit inverse. -/
def diagonalLinearEquiv (s t : K) (hs : s ≠ 0) (ht : t ≠ 0) :
    (K × K) ≃ₗ[K] (K × K) where
  toFun p := (s * p.1, t * p.2)
  invFun p := (p.1 / s, p.2 / t)
  left_inv p := by ext <;> simp [hs, ht]
  right_inv p := by ext <;> dsimp <;> field_simp
  map_add' p q := by ext <;> dsimp <;> ring
  map_smul' r p := by ext <;> dsimp <;> ring

/-- An invertible diagonal affine map, including an explicit inverse function. -/
def diagonalAffineEquiv (s t : K) (q : K × K) (hs : s ≠ 0) (ht : t ≠ 0) :
    (K × K) ≃ᵃ[K] (K × K) where
  toFun p := (s * p.1 + q.1, t * p.2 + q.2)
  invFun p := ((p.1 - q.1) / s, (p.2 - q.2) / t)
  left_inv p := by ext <;> simp [hs, ht]
  right_inv p := by ext <;> dsimp <;> field_simp <;> ring
  linear := diagonalLinearEquiv s t hs ht
  map_vadd' p v := by ext <;> dsimp [diagonalLinearEquiv] <;> ring

/-- Affine equivalence on all of the repaired domain, with no genericity restriction. -/
def transportEquiv (y z : Mat₂ K) (h : TransportDomain y z)
    (hy : y.det ≠ 0) (hz : z.det ≠ 0) : (K × K) ≃ᵃ[K] (K × K) :=
  diagonalAffineEquiv (multipliers y z).1 (multipliers y z).2 (offset y z)
    (multipliers_ne_zero h hy hz).1 (multipliers_ne_zero h hy hz).2

@[simp] theorem transportEquiv_apply (y z : Mat₂ K) (h : TransportDomain y z)
    (hy : y.det ≠ 0) (hz : z.det ≠ 0) (p : K × K) :
    transportEquiv y z h hy hz p = transport y z p := rfl

@[simp] theorem transportEquiv_symm_apply (y z : Mat₂ K) (h : TransportDomain y z)
    (hy : y.det ≠ 0) (hz : z.det ≠ 0) (p : K × K) :
    (transportEquiv y z h hy hz).symm p =
      ((p.1 - (offset y z).1) / (multipliers y z).1,
        (p.2 - (offset y z).2) / (multipliers y z).2) := rfl

/-- The nonzero denominators and the local equation imply affine transport. -/
theorem gamma_transport {x y z u v w : Mat₂ K}
    (h : LocalEquation x y z u v w) (hu : u.det ≠ 0) (hz : z.det ≠ 0)
    (hin : a x * a y * d x * d y ≠ 0) : gamma u = transport y z (gamma x) := by
  obtain ⟨hau, hdu⟩ := output_diagonal_ne_zero h hu hz hin
  have hax := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
    (mul_ne_zero_iff.mp hin).1).1).1
  have hay := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
    (mul_ne_zero_iff.mp hin).1).1).2
  have hdx := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hin).1).2
  have hdy := (mul_ne_zero_iff.mp hin).2
  apply Prod.ext <;> dsimp [gamma, transport, multipliers, offset]
  · field_simp [hau, hax, hay]
    linear_combination cleared_eta h
  · field_simp [hdu, hdx, hdy, hz]
    have hc := cleared_sigma h
    simp only [Matrix.det_fin_two] at hc ⊢
    linear_combination hc

/-- Translation obtained on the diagonal `y = z`. -/
def diagonalTranslation (y : Mat₂ K) : K × K :=
  (b y * c y / a y, -(b y * c y / (d y * y.det)))

theorem transport_diagonal (y : Mat₂ K) (ha : a y ≠ 0) (hd : d y ≠ 0)
    (hdet : y.det ≠ 0) (p : K × K) :
    transport y y p = p + diagonalTranslation y := by
  ext <;> simp [transport, multipliers, offset, diagonalTranslation, ha, hd, hdet]

theorem diagonalTranslation_ne_zero (y : Mat₂ K) (ha : a y ≠ 0)
    (hbc : b y * c y ≠ 0) : diagonalTranslation y ≠ 0 := by
  intro h
  have hf := congrArg Prod.fst h
  exact (div_ne_zero hbc ha) hf

/-- The exact slope, before any irreducibility or constant-determinant argument. -/
theorem diagonalTranslation_slope (y : Mat₂ K)
    (ha : a y ≠ 0) (hd : d y ≠ 0) (hdet : y.det ≠ 0)
    (hbc : b y * c y ≠ 0) :
    (diagonalTranslation y).2 / (diagonalTranslation y).1 =
      -a y / (d y * y.det) := by
  dsimp [diagonalTranslation]
  field_simp
  simp [hbc]

/-- Parallel diagonal translations force this relation, not constant determinant alone. -/
theorem diagonalTranslation_parallel_iff (y : Mat₂ K) (lam : K)
    (ha : a y ≠ 0) (hd : d y ≠ 0) (hdet : y.det ≠ 0)
    (hbc : b y * c y ≠ 0) :
    (diagonalTranslation y).2 = lam * (diagonalTranslation y).1 ↔
      a y = -lam * d y * y.det := by
  have ht : (diagonalTranslation y).1 ≠ 0 := div_ne_zero hbc ha
  rw [← div_eq_iff ht, diagonalTranslation_slope y ha hd hdet hbc]
  field_simp
  constructor <;> intro h <;> linear_combination -h

/-- Rescale the two off-diagonal entries reciprocally. -/
def rescaleOffDiagonal (y : Mat₂ K) (t : K) : Mat₂ K :=
  !![a y, t * b y; c y / t, d y]

theorem det_rescaleOffDiagonal (y : Mat₂ K) (t : K) (ht : t ≠ 0) :
    (rescaleOffDiagonal y t).det = y.det := by
  simp [rescaleOffDiagonal, Matrix.det_fin_two]
  field_simp

/-- The exceptional-surface equations. -/
def ExceptionalSurface (r delta : K) : Set (Mat₂ K) :=
  {y | a y = r * d y ∧ y.det = delta}

theorem rescale_mem_exceptional {y : Mat₂ K} {r delta t : K}
    (hy : y ∈ ExceptionalSurface r delta) (ht : t ≠ 0) :
    rescaleOffDiagonal y t ∈ ExceptionalSurface r delta := by
  exact ⟨hy.1, (det_rescaleOffDiagonal y t ht).trans hy.2⟩

theorem transportDomain_rescale {y : Mat₂ K} (ha : a y ≠ 0) (hd : d y ≠ 0)
    (t : K) : TransportDomain y (rescaleOffDiagonal y t) := by
  exact (transportDomain_iff _ _).mpr ⟨ha, hd, ha, hd⟩

theorem multipliers_rescale (y : Mat₂ K) (t : K) (ht : t ≠ 0)
    (ha : a y ≠ 0) (hd : d y ≠ 0) (hdet : y.det ≠ 0) :
    multipliers y (rescaleOffDiagonal y t) = (1, 1) := by
  unfold multipliers
  rw [det_rescaleOffDiagonal y t ht]
  change (a y / a y, d y * y.det / (d y * y.det)) = (1, 1)
  simp [ha, hd, hdet]

theorem transport_rescale (y : Mat₂ K) (t : K) (ht : t ≠ 0)
    (ha : a y ≠ 0) (hd : d y ≠ 0) (hdet : y.det ≠ 0) (p : K × K) :
    transport y (rescaleOffDiagonal y t) p = p + offset y (rescaleOffDiagonal y t) := by
  ext <;> simp [transport, multipliers_rescale y t ht ha hd hdet]

/-- The two explicit translations are independent when `t² ≠ 1`. -/
theorem translation_pair_determinant (y : Mat₂ K) (t : K) (ht : t ≠ 0)
    (ha : a y ≠ 0) (hd : d y ≠ 0) (hdet : y.det ≠ 0) :
    planeDet (diagonalTranslation y) (offset y (rescaleOffDiagonal y t)) =
      (b y * c y) ^ 2 * (t ^ 2 - 1) / (t * a y * d y * y.det) := by
  dsimp [planeDet, diagonalTranslation, offset]
  rw [det_rescaleOffDiagonal y t ht]
  dsimp [rescaleOffDiagonal]
  field_simp
  ring

/-- A fixed explicit rescaling gives independent translations in characteristic zero. -/
theorem translation_pair_independent [CharZero K] (y : Mat₂ K)
    (ha : a y ≠ 0) (hd : d y ≠ 0) (hdet : y.det ≠ 0)
    (hbc : b y * c y ≠ 0) :
    planeDet (diagonalTranslation y) (offset y (rescaleOffDiagonal y 2)) ≠ 0 := by
  rw [translation_pair_determinant y 2 (by norm_num) ha hd hdet]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hbc) (by norm_num))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) hd) hdet)

/-- Every exceptional surface with nonzero parameters contains a point in the full chart. -/
theorem exists_exceptional_chart [CharZero K] (r delta : K) (hr : r ≠ 0) :
    ∃ y ∈ ExceptionalSurface r delta, a y ≠ 0 ∧ d y ≠ 0 ∧ b y * c y ≠ 0 := by
  by_cases h : r = delta
  · refine ⟨!![2 * r, 1; 3 * r, 2], ?_, ?_, ?_, ?_⟩
    · constructor
      · dsimp
        ring
      · simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        linear_combination h
    · exact mul_ne_zero (by norm_num) hr
    · norm_num
    · simpa using mul_ne_zero (by norm_num : (3 : K) ≠ 0) hr
  · refine ⟨!![r, 1; r - delta, 1], ?_, hr, one_ne_zero, ?_⟩
    · constructor
      · simp
      · simp [Matrix.det_fin_two]
    · simpa using sub_ne_zero.mpr h

/-- Two particular elements of the transport family already rule out a proper closed set. -/
theorem eq_univ_of_rescale_transports [CharZero K] {B : Set (K × K)}
    (hB : IsPolynomialClosed B) (hne : B.Nonempty) (y : Mat₂ K)
    (ha : a y ≠ 0) (hd : d y ≠ 0) (hdet : y.det ≠ 0) (hbc : b y * c y ≠ 0)
    (hdiag : ∀ p ∈ B, transport y y p ∈ B)
    (hcross : ∀ p ∈ B, transport y (rescaleOffDiagonal y 2) p ∈ B) :
    B = Set.univ := by
  apply eq_univ_of_two_translations hB hne (diagonalTranslation y)
    (offset y (rescaleOffDiagonal y 2)) (translation_pair_independent y ha hd hdet hbc)
  · simpa only [transport_diagonal y ha hd hdet] using hdiag
  · simpa only [transport_rescale y 2 (by norm_num) ha hd hdet] using hcross

/-- No nonempty proper polynomial closed set is invariant under the exceptional family.
Forward invariance suffices; a closed curve is included in this statement. -/
theorem exceptional_invariant_eq_univ [CharZero K] {B : Set (K × K)}
    (hB : IsPolynomialClosed B) (hne : B.Nonempty) (r delta : K)
    (hr : r ≠ 0) (hdelta : delta ≠ 0)
    (hinv : ∀ y ∈ ExceptionalSurface r delta, ∀ z ∈ ExceptionalSurface r delta,
      TransportDomain y z → ∀ p ∈ B, transport y z p ∈ B) : B = Set.univ := by
  obtain ⟨y, hy, ha, hd, hbc⟩ := exists_exceptional_chart r delta hr
  have hdet : y.det ≠ 0 := hy.2 ▸ hdelta
  apply eq_univ_of_rescale_transports hB hne y ha hd hdet hbc
  · exact hinv y hy y hy ((transportDomain_iff _ _).mpr ⟨ha, hd, ha, hd⟩)
  · exact hinv y hy (rescaleOffDiagonal y 2)
      (rescale_mem_exceptional hy (by norm_num)) (transportDomain_rescale ha hd 2)

/-- The exceptional unit-multiplier map shifts every parallel line transversely. -/
theorem rescale_transverse_shift [CharZero K] (y : Mat₂ K) (lam : K)
    (ha : a y ≠ 0) (hd : d y ≠ 0) (hdet : y.det ≠ 0) (hbc : b y * c y ≠ 0)
    (hparallel : (diagonalTranslation y).2 = lam * (diagonalTranslation y).1) :
    transverseCoordinate lam (offset y (rescaleOffDiagonal y 2)) ≠ 0 ∧
      ∀ p : K × K, transverseCoordinate lam (transport y (rescaleOffDiagonal y 2) p) =
        transverseCoordinate lam p +
          transverseCoordinate lam (offset y (rescaleOffDiagonal y 2)) := by
  constructor
  · intro hzero
    apply translation_pair_independent y ha hd hdet hbc
    dsimp [planeDet]
    rw [hparallel]
    dsimp [transverseCoordinate] at hzero
    linear_combination (diagonalTranslation y).1 * hzero
  · intro p
    rw [transport_rescale y 2 (by norm_num) ha hd hdet]
    dsimp [transverseCoordinate]
    ring

/-- Slope preservation supplies the additional square-determinant relation. -/
theorem det_sq_eq_of_slope_preserving {y z : Mat₂ K} {lam : K}
    (ha : a y ≠ 0) (hdy : d y ≠ 0) (hdz : d z ≠ 0) (hdetz : z.det ≠ 0)
    (hy : a y = -lam * d y * y.det) (hz : a z = -lam * d z * z.det)
    (hm : (multipliers y z).1 = (multipliers y z).2) : z.det ^ 2 = y.det ^ 2 := by
  have hlam : lam ≠ 0 := by
    intro hzero
    exact ha (by simpa [hzero] using hy)
  change a z / a y = d z * y.det / (d y * z.det) at hm
  field_simp at hm
  have hf : (lam * d y * d z) * (z.det ^ 2 - y.det ^ 2) = 0 := by
    linear_combination -hm + (d y * z.det) * hz - (d z * y.det) * hy
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left
    (mul_ne_zero (mul_ne_zero hlam hdy) hdz))

/-- Scalar multiplication fixes the actual column-direction map. -/
theorem gamma_smul (y : Mat₂ K) (s : K) (hs : s ≠ 0) :
    gamma (s • y) = gamma y := by
  ext <;> exact mul_div_mul_left _ _ hs

/-- The alternate expression in the question scales by `s⁻²` in its second coordinate. -/
theorem gamma_with_det_smul (y : Mat₂ K) (s : K) (hs : s ≠ 0)
    (hd : d y ≠ 0) (hdet : y.det ≠ 0) :
    (c (s • y) / a (s • y), b (s • y) / (d (s • y) * (s • y).det)) =
      (c y / a y, (s ^ 2)⁻¹ * (b y / (d y * y.det))) := by
  apply Prod.ext
  · exact mul_div_mul_left _ _ hs
  · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.det_smul, Fintype.card_fin]
    field_simp

theorem smul_ne_self (y : Mat₂ K) (hdet : y.det ≠ 0) (s : K) (hs : s ≠ 1) :
    s • y ≠ y := by
  intro heq
  have hzero : (s - 1) • y = 0 := by rw [sub_smul, one_smul, heq, sub_self]
  have hy : y = 0 := (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hs)
  exact hdet (by simp [hy])

/-- The scalar obstruction to column-direction injectivity. This is independent of covers. -/
theorem not_injOn_gamma_of_scalar_invariant {X : Set (Mat₂ K)}
    (hne : X.Nonempty) (hGL : ∀ y ∈ X, y.det ≠ 0) (s : K) (hs : s ≠ 0)
    (hs1 : s ≠ 1) (hscalar : ∀ y ∈ X, s • y ∈ X) : ¬ Set.InjOn gamma X := by
  intro hinj
  obtain ⟨y, hy⟩ := hne
  exact smul_ne_self y (hGL y hy) s hs1
    (hinj (hscalar y hy) hy (gamma_smul y s hs))

/-- Coordinates used to state algebraic irreducibility without a chosen topology on `K`. -/
def blockCoordinates (M : Mat₂ K) : Fin 4 → K := ![a M, b M, c M, d M]

def blockDetPolynomial : MvPolynomial (Fin 4) K :=
  MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2

@[simp] theorem eval_blockDetPolynomial (M : Mat₂ K) :
    MvPolynomial.eval (blockCoordinates M) blockDetPolynomial = M.det := by
  simp [blockDetPolynomial, blockCoordinates, Matrix.det_fin_two]

/-- Algebraic irreducibility: the ring of restricted coordinate polynomials is a domain.
This is the product-vanishing characterization of Zariski irreducibility. -/
def IsPolynomialIrreducible (X : Set (Mat₂ K)) : Prop :=
  X.Nonempty ∧ ∀ f g : MvPolynomial (Fin 4) K,
    (∀ M ∈ X, MvPolynomial.eval (blockCoordinates M) f *
      MvPolynomial.eval (blockCoordinates M) g = 0) →
    (∀ M ∈ X, MvPolynomial.eval (blockCoordinates M) f = 0) ∨
      (∀ M ∈ X, MvPolynomial.eval (blockCoordinates M) g = 0)

/-- Irreducibility selects a single sign from the square-determinant relation. -/
theorem det_constant_of_sq_constant [CharZero K] {X : Set (Mat₂ K)}
    (hX : IsPolynomialIrreducible X) {y : Mat₂ K} (hy : y ∈ X) (hdet : y.det ≠ 0)
    (hsq : ∀ z ∈ X, z.det ^ 2 = y.det ^ 2) : ∀ z ∈ X, z.det = y.det := by
  obtain hminus | hplus := hX.2
    (blockDetPolynomial - MvPolynomial.C y.det)
    (blockDetPolynomial + MvPolynomial.C y.det) (by
      intro z hz
      simp only [map_sub, map_add, MvPolynomial.eval_C, eval_blockDetPolynomial]
      linear_combination hsq z hz)
  · intro z hz
    simpa only [map_sub, MvPolynomial.eval_C, eval_blockDetPolynomial,
      sub_eq_zero] using hminus z hz
  · have hzero : (2 : K) * y.det = 0 := by
      have hp := hplus y hy
      simp only [map_add, MvPolynomial.eval_C, eval_blockDetPolynomial] at hp
      linear_combination hp
    exact (hdet ((mul_eq_zero.mp hzero).resolve_left (by norm_num))).elim

/-- The exact exceptional coordinate equations follow from parallel diagonal
translations, slope preservation, and irreducibility. No dimension argument is implicit. -/
theorem exceptional_of_parallel_slope_preserving [CharZero K] {X : Set (Mat₂ K)}
    (hX : IsPolynomialIrreducible X) (lam : K)
    (hchart : ∀ y ∈ X, a y ≠ 0 ∧ d y ≠ 0 ∧ y.det ≠ 0 ∧ b y * c y ≠ 0)
    (hparallel : ∀ y ∈ X,
      (diagonalTranslation y).2 = lam * (diagonalTranslation y).1)
    (hslope : ∀ y ∈ X, ∀ z ∈ X, (multipliers y z).1 = (multipliers y z).2) :
    ∃ r delta : K, r ≠ 0 ∧ delta ≠ 0 ∧ X ⊆ ExceptionalSurface r delta := by
  obtain ⟨y, hy⟩ := hX.1
  have hrelation : ∀ z ∈ X, a z = -lam * d z * z.det := by
    intro z hz
    obtain ⟨ha, hd, hdet, hbc⟩ := hchart z hz
    exact (diagonalTranslation_parallel_iff z lam ha hd hdet hbc).mp (hparallel z hz)
  obtain ⟨ha, hd, hdet, _⟩ := hchart y hy
  have hconstant : ∀ z ∈ X, z.det = y.det :=
    det_constant_of_sq_constant hX hy hdet (by
      intro z hz
      exact det_sq_eq_of_slope_preserving ha hd (hchart z hz).2.1
        (hchart z hz).2.2.1 (hrelation y hy) (hrelation z hz) (hslope y hy z hz))
  have hlam : lam ≠ 0 := by
    intro hzero
    exact ha (by simpa [hzero] using hrelation y hy)
  refine ⟨-lam * y.det, y.det, mul_ne_zero (neg_ne_zero.mpr hlam) hdet, hdet, ?_⟩
  intro z hz
  refine ⟨?_, hconstant z hz⟩
  rw [hrelation z hz, hconstant z hz]
  ring

/-- Invariance of a proper closed set with a nonzero translation direction
provides the slope-preservation hypothesis of the exceptional-surface argument. -/
theorem exceptional_of_closed_invariance [CharZero K] {X : Set (Mat₂ K)}
    (hX : IsPolynomialIrreducible X) (lam : K) (hlam : lam ≠ 0)
    (hchart : ∀ y ∈ X, a y ≠ 0 ∧ d y ≠ 0 ∧ y.det ≠ 0 ∧ b y * c y ≠ 0)
    (hparallel : ∀ y ∈ X,
      (diagonalTranslation y).2 = lam * (diagonalTranslation y).1)
    {B : Set (K × K)} (hB : IsPolynomialClosed B) (hne : B.Nonempty)
    (hproper : B ≠ Set.univ)
    (htrans : ∀ p ∈ B, p + (1, lam) ∈ B)
    (hinv : ∀ y ∈ X, ∀ z ∈ X, ∀ p ∈ B, transport y z p ∈ B) :
    ∃ r delta : K, r ≠ 0 ∧ delta ≠ 0 ∧ X ⊆ ExceptionalSurface r delta := by
  apply exceptional_of_parallel_slope_preserving hX lam hchart hparallel
  intro y hy z hz
  exact diagonal_factors_eq_of_closed_translation hB hne hproper lam hlam
    (scalar_translation_of_translation hB (1, lam) htrans)
    (multipliers y z).1 (multipliers y z).2 (offset y z).1 (offset y z).2
    (hinv y hy z hz)

/-- Pullback of coordinate polynomials by scalar multiplication. -/
def scaleBlockPolynomial (s : K) (f : MvPolynomial (Fin 4) K) :
    MvPolynomial (Fin 4) K :=
  MvPolynomial.eval₂ MvPolynomial.C (fun i => MvPolynomial.C s * MvPolynomial.X i) f

@[simp] theorem eval_scaleBlockPolynomial (s : K) (f : MvPolynomial (Fin 4) K)
    (M : Mat₂ K) :
    MvPolynomial.eval (blockCoordinates M) (scaleBlockPolynomial s f) =
      MvPolynomial.eval (blockCoordinates (s • M)) f := by
  rw [scaleBlockPolynomial, ← MvPolynomial.eval_assoc]
  congr 2
  funext i
  fin_cases i <;> simp [blockCoordinates, Matrix.smul_apply, smul_eq_mul]

/-- Scalar symmetry obstructs injectivity on every nonempty principal chart,
not just injectivity on the whole set. This is the generic scalar obstruction.
The covering argument relating unique local outputs to this property is not assumed here. -/
theorem not_injOn_gamma_principal_of_scalar_invariant
    {X : Set (Mat₂ K)} (hX : IsPolynomialIrreducible X)
    (hGL : ∀ M ∈ X, M.det ≠ 0) (s : K) (hs : s ≠ 0) (hs1 : s ≠ 1)
    (hscalar : (fun M : Mat₂ K => s • M) '' X = X)
    (f : MvPolynomial (Fin 4) K)
    (hchart : ∃ M ∈ X, MvPolynomial.eval (blockCoordinates M) f ≠ 0) :
    ¬ Set.InjOn gamma {M ∈ X | MvPolynomial.eval (blockCoordinates M) f ≠ 0} := by
  intro hinj
  obtain ⟨y, hy, hfy⟩ := hchart
  have hprod : ∀ M ∈ X, MvPolynomial.eval (blockCoordinates M) f *
      MvPolynomial.eval (blockCoordinates M) (scaleBlockPolynomial s f) = 0 := by
    intro M hM
    rw [eval_scaleBlockPolynomial]
    by_contra hne
    obtain ⟨hf, hfs⟩ := mul_ne_zero_iff.mp hne
    have hsm : s • M ∈ X := hscalar ▸ Set.mem_image_of_mem (fun N => s • N) hM
    exact (smul_ne_self M (hGL M hM) s hs1
      (hinj ⟨hsm, hfs⟩ ⟨hM, hf⟩ (gamma_smul M s hs))).elim
  obtain hf | hsf := hX.2 f (scaleBlockPolynomial s f) hprod
  · exact hfy (hf y hy)
  · obtain ⟨M, hM, hMy⟩ := (hscalar.symm ▸ hy : y ∈ (fun N : Mat₂ K => s • N) '' X)
    change s • M = y at hMy
    have hz := hsf M hM
    rw [eval_scaleBlockPolynomial, hMy] at hz
    exact hfy hz

/-- Right rigidity at an invertible point, expressed through its diagonal orbit. -/
def RightRigidAt (X : Set (Mat₂ K)) (M : Mat₂ K) : Prop :=
  ∀ alpha beta : K, alpha ≠ 0 → beta ≠ 0 →
    M * Matrix.diagonal ![alpha, beta] ∈ X → alpha = 1 ∧ beta = 1

/-- Scalar symmetry directly violates right rigidity at every point. -/
theorem not_rightRigidAt_of_scalar_invariant {X : Set (Mat₂ K)}
    (s : K) (hs : s ≠ 0) (hs1 : s ≠ 1)
    (hscalar : ∀ M ∈ X, s • M ∈ X) {M : Mat₂ K} (hM : M ∈ X) :
    ¬ RightRigidAt X M := by
  intro hrig
  have heq : M * Matrix.diagonal ![s, s] = s • M := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, mul_comm]
  exact hs1 (hrig s s hs hs (heq ▸ hscalar M hM)).1

/-- Algebraic closedness in a finite dimensional parameter space. -/
def IsParameterPolynomialClosed {n : ℕ} (Z : Set (Fin n → K)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin n) K), ∀ a, a ∈ Z ↔ ∀ f ∈ S, MvPolynomial.eval a f = 0

abbrev DiagonalAffineParameters (K : Type*) := Fin 6 → K

/-- Coordinates are slope, translation, slope, translation, inverse slope, inverse slope. -/
def diagonalAffineValid (a : DiagonalAffineParameters K) : Prop :=
  a 0 * a 4 = 1 ∧ a 2 * a 5 = 1

def diagonalAffineApply (a : DiagonalAffineParameters K) (p : Plane K) : Plane K :=
  (a 0 * p.1 + a 1, a 2 * p.2 + a 3)

def diagonalAffineInverseApply (a : DiagonalAffineParameters K) (p : Plane K) : Plane K :=
  (a 4 * (p.1 - a 1), a 5 * (p.2 - a 3))

def diagonalAffinePullback (p : Plane K) (f : PlanePolynomial K) : MvPolynomial (Fin 6) K :=
  MvPolynomial.eval₂ MvPolynomial.C
    ![MvPolynomial.X 0 * MvPolynomial.C p.1 + MvPolynomial.X 1,
      MvPolynomial.X 2 * MvPolynomial.C p.2 + MvPolynomial.X 3] f

def diagonalAffineInversePullback (p : Plane K) (f : PlanePolynomial K) :
    MvPolynomial (Fin 6) K :=
  MvPolynomial.eval₂ MvPolynomial.C
    ![MvPolynomial.X 4 * (MvPolynomial.C p.1 - MvPolynomial.X 1),
      MvPolynomial.X 5 * (MvPolynomial.C p.2 - MvPolynomial.X 3)] f

@[simp] theorem eval_diagonalAffinePullback (a : DiagonalAffineParameters K)
    (p : Plane K) (f : PlanePolynomial K) :
    MvPolynomial.eval a (diagonalAffinePullback p f) = planeEval f (diagonalAffineApply a p) := by
  rw [diagonalAffinePullback, ← MvPolynomial.eval_assoc]
  congr 2
  funext i
  fin_cases i <;> simp [planeCoordinates, diagonalAffineApply]

@[simp] theorem eval_diagonalAffineInversePullback (a : DiagonalAffineParameters K)
    (p : Plane K) (f : PlanePolynomial K) :
    MvPolynomial.eval a (diagonalAffineInversePullback p f) =
      planeEval f (diagonalAffineInverseApply a p) := by
  rw [diagonalAffineInversePullback, ← MvPolynomial.eval_assoc]
  congr 2
  funext i
  fin_cases i <;> simp [planeCoordinates, diagonalAffineInverseApply]

theorem diagonalAffineApply_inverse (a : DiagonalAffineParameters K)
    (ha : diagonalAffineValid a) (p : Plane K) :
    diagonalAffineApply a (diagonalAffineInverseApply a p) = p := by
  simp [diagonalAffineApply, diagonalAffineInverseApply, ← mul_assoc, ha.1, ha.2]

theorem diagonalAffineInverseApply_apply (a : DiagonalAffineParameters K)
    (ha : diagonalAffineValid a) (p : Plane K) :
    diagonalAffineInverseApply a (diagonalAffineApply a p) = p := by
  simp [diagonalAffineApply, diagonalAffineInverseApply, ← mul_assoc,
    mul_comm (a 4) (a 0), mul_comm (a 5) (a 2), ha.1, ha.2]

theorem diagonalAffine_image_eq_iff (a : DiagonalAffineParameters K)
    (ha : diagonalAffineValid a) (Z : Set (Plane K)) :
    diagonalAffineApply a '' Z = Z ↔
      (∀ p ∈ Z, diagonalAffineApply a p ∈ Z) ∧
      (∀ p ∈ Z, diagonalAffineInverseApply a p ∈ Z) := by
  constructor
  · intro h
    refine ⟨fun p hp => h ▸ Set.mem_image_of_mem (diagonalAffineApply a) hp, ?_⟩
    intro p hp
    obtain ⟨q, hq, rfl⟩ := (h.symm ▸ hp : p ∈ diagonalAffineApply a '' Z)
    simpa only [diagonalAffineInverseApply_apply a ha] using hq
  · rintro ⟨hf, hb⟩
    exact Set.Subset.antisymm (Set.image_subset_iff.mpr hf)
      (fun p hp => ⟨diagonalAffineInverseApply a p, hb p hp, diagonalAffineApply_inverse a ha p⟩)

/-- The stabilizer is algebraically closed in the six coordinates including inverse slopes. -/
theorem isParameterPolynomialClosed_diagonalAffineStabilizer
    (Z : Set (Plane K)) (hZ : IsPolynomialClosed Z) :
    IsParameterPolynomialClosed
      {a : DiagonalAffineParameters K | diagonalAffineValid a ∧ diagonalAffineApply a '' Z = Z} := by
  obtain ⟨S, hS⟩ := hZ
  refine ⟨{MvPolynomial.X 0 * MvPolynomial.X 4 - 1,
      MvPolynomial.X 2 * MvPolynomial.X 5 - 1} ∪
    (⋃ p ∈ Z, diagonalAffinePullback p '' S) ∪
    (⋃ p ∈ Z, diagonalAffineInversePullback p '' S), ?_⟩
  intro a
  simp only [Set.mem_ofPred_eq, Set.forall_mem_union, Set.forall_mem_insert,
    Set.forall_mem_singleton, Set.forall_mem_iUnion, Set.forall_mem_image,
    MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_X, map_one,
    sub_eq_zero, eval_diagonalAffinePullback, eval_diagonalAffineInversePullback, ← hS]
  simpa only [diagonalAffineValid, and_assoc] using
    (and_congr_right fun ha => diagonalAffine_image_eq_iff a ha Z)

end IntegrableSystems.Simplex.TetrahedronColDir
