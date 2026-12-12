module

public import IntegrableSystems.Simplex.GaugeClass3.GenericRigid
public import IntegrableSystems.Simplex.TGL2BirCurveFinal.General

/-!
# The leaf `L_κ = [[κ + b c, b], [c, 1]]`: a birational tetrahedron map

For `κ ≠ 0` the polynomial family `L_κ(b, c) = [[κ + b c, b], [c, 1]]` on `𝔸²` is the constant
determinant surface `{det = κ, d = 1}`, the member `n = 0` of the monomial surfaces
`{det = κ, a^n d^(n+1) = γ}` (`SClassDimTest.tetrahedron_of_det_monomial'`, which needs `n ≥ 1`
because it assumes local uniqueness at every input and `Omega6` at every state).

Both triple products of the original local equation

    A₁₂(u) A₁₃(v) A₂₃(w) = A₂₃(z) A₁₃(y) A₁₂(x)          (q = (x, y, z), q' = (u, v, w))

have last row `(·, ·, 1)`, determinant `κ³` and `(2,2)` entry `κ + m₃₂ m₂₃`. So six entries
(`Six`: `m₁₂, m₁₃, m₂₁, m₂₃, m₃₁, m₃₂`) determine the product, and `solve` inverts the six entries
of `forward` explicitly:

    c₂ = m₃₁,  c₃ = m₃₂,  b₁ = (m₁₂ − m₃₂ m₁₃) / κ,  b₂ = ((κ + m₃₂ m₂₃) m₁₃ − m₂₃ m₁₂) / κ²,
    c₁ = m₂₁ / (b₂ m₃₁ + κ),  b₃ = m₂₃ − b₂ c₁.

Main results, for every field `K` and every `κ ≠ 0`:

* `local_iff`: for every input in `Domain κ` (one guard polynomial), a candidate output in `X³`
  solves the local equation if and only if it equals `localMap κ` of the input (unique output);
* `inverse_local_iff`: for every output in `InvDomain κ`, a candidate input solves it if and only
  if it equals `invMap κ` of the output (unique input), where `invMap κ = s ∘ localMap κ ∘ s` and
  `s` exchanges `b` and `c` in every label (`L_κ(c, b) = L_κ(b, c)ᵀ`).

For the polynomial family `polyBlock κ` on `𝔸²`, over every infinite field:

* `generically_poly_local_iff`, `generically_poly_inverse_local_iff`: birationality in the form of
  `TGL2Birational.BirationalClaim` (generic unique output and generic unique input);
* `dominantSteps`: the four step maps of the local map and of the inverse are dominant;
* `rightRigidAt`: the family is right rigid at every label (`d = 1` and `det = κ`);
* `generically_tetrahedron`: the local map `polyMap κ` satisfies the tetrahedron equation at a
  generic state (`GaugeClass3.generically_tetrahedron_of_rightRigid_poly`);
* `leaf_birational_tetrahedron`: all of this in one statement.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.QuickOpen.Leaf

open MvPolynomial Matrix
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic (Generically evalBlock tripleOf stateOf mapTriple
  conjMap eq_conjMap_iff pairEquiv pairEquiv_apply)
open IntegrableSystems.Simplex.TGL2BirCurveGeneric (RatOn DominantSteps)
open IntegrableSystems.Simplex.GaugeClass3 (RightRigidAt GenericallyRightRigid)

/-- A label is a pair `(b, c)`; the block is `[[κ + b c, b], [c, 1]]`. -/
abbrev Label (K : Type*) := K × K

/-- Six entries of a `3 × 3` matrix with last row `(·, ·, 1)`. -/
@[ext]
structure Six (K : Type*) where
  /-- Entry `(1,2)`. -/
  m12 : K
  /-- Entry `(1,3)`. -/
  m13 : K
  /-- Entry `(2,1)`. -/
  m21 : K
  /-- Entry `(2,3)`. -/
  m23 : K
  /-- Entry `(3,1)`. -/
  m31 : K
  /-- Entry `(3,2)`. -/
  m32 : K

section Polynomial

variable {R : Type*} [CommRing R] (κ : R)

namespace Six

variable (M : Six R)

/-- `κ²` times the denominator `b₂ m₃₁ + κ` of `solve`. -/
def guard : R := ((κ + M.m32 * M.m23) * M.m13 - M.m23 * M.m12) * M.m31 + κ ^ 3

/-- `κ` times the `(1,1)` entry, from the determinant `κ³`. -/
def top : R :=
  κ ^ 3 + M.m12 * (M.m21 - M.m23 * M.m31) - M.m13 * (M.m21 * M.m32 - (κ + M.m32 * M.m23) * M.m31)

end Six

/-- Six entries of `A₁₂(u) A₁₃(v) A₂₃(w)`. -/
def forward : Triple (Label R) → Six R
  | ((b1, c1), (b2, c2), (b3, c3)) =>
    { m12 := b1 * (c3 * (b2 * c1 + b3) + κ) + b2 * c3 * κ
      m13 := b1 * (b2 * c1 + b3) + b2 * κ
      m21 := c1 * (b2 * c2 + κ)
      m23 := b2 * c1 + b3
      m31 := c2
      m32 := c3 }

/-- Six entries of `A₂₃(z) A₁₃(y) A₁₂(x)`. -/
def reverse : Triple (Label R) → Six R
  | ((x1, y1), (x2, y2), (x3, y3)) =>
    { m12 := x1 * (κ + x2 * y2)
      m13 := x2
      m21 := κ * y1 + x3 * (y2 * (κ + x1 * y1) + y1 * y3)
      m23 := x3
      m31 := y2 * (κ + x1 * y1) + y1 * y3
      m32 := x1 * y2 + y3 }

/-- The `(1,1)` entry of `A₁₂(u) A₁₃(v) A₂₃(w)`. -/
def fwd11 : Triple (Label R) → R
  | ((b1, c1), (b2, c2), _) => (κ + b1 * c1) * (κ + b2 * c2)

/-- The `(1,1)` entry of `A₂₃(z) A₁₃(y) A₁₂(x)`. -/
def rev11 : Triple (Label R) → R
  | ((x1, y1), (x2, y2), _) => (κ + x1 * y1) * (κ + x2 * y2)

theorem top_forward (q : Triple (Label R)) : (forward κ q).top κ = κ * fwd11 κ q := by
  obtain ⟨⟨b1, c1⟩, ⟨b2, c2⟩, ⟨b3, c3⟩⟩ := q
  simp only [forward, fwd11, Six.top]
  ring

theorem top_reverse (q : Triple (Label R)) : (reverse κ q).top κ = κ * rev11 κ q := by
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩⟩ := q
  simp only [reverse, rev11, Six.top]
  ring

/-- Exchange the two coordinates of a label: `L_κ (swap l) = (L_κ l)ᵀ`. -/
def swap (l : Label R) : Label R := (l.2, l.1)

/-- Exchange the coordinates of all three labels. -/
def swapTriple (q : Triple (Label R)) : Triple (Label R) := (swap q.1, swap q.2.1, swap q.2.2)

omit [CommRing R] in
@[simp] theorem swapTriple_swapTriple (q : Triple (Label R)) : swapTriple (swapTriple q) = q :=
  rfl

end Polynomial

variable {K : Type*} [Field K] (κ : K)

/-- The block `[[κ + b c, b], [c, 1]]`. -/
def block (l : Label K) : Matrix (Fin 2) (Fin 2) K :=
  !![κ + l.1 * l.2, l.1; l.2, 1]

theorem block_det (l : Label K) : (block κ l).det = κ := by
  simp [block, Matrix.det_fin_two]

theorem block_swap (l : Label K) : block κ (swap l) = (block κ l)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block, swap, mul_comm]

/-- The full forward product. -/
def fwdMat (q' : Triple (Label K)) : Matrix (Fin 3) (Fin 3) K :=
  !![fwd11 κ q', (forward κ q').m12, (forward κ q').m13;
    (forward κ q').m21, κ + (forward κ q').m32 * (forward κ q').m23, (forward κ q').m23;
    (forward κ q').m31, (forward κ q').m32, 1]

/-- The full reverse product. -/
def revMat (q : Triple (Label K)) : Matrix (Fin 3) (Fin 3) K :=
  !![rev11 κ q, (reverse κ q).m12, (reverse κ q).m13;
    (reverse κ q).m21, κ + (reverse κ q).m32 * (reverse κ q).m23, (reverse κ q).m23;
    (reverse κ q).m31, (reverse κ q).m32, 1]

theorem forward_product (q' : Triple (Label K)) :
    emb12 (block κ q'.1) * emb13 (block κ q'.2.1) * emb23 (block κ q'.2.2) = fwdMat κ q' := by
  obtain ⟨⟨b1, c1⟩, ⟨b2, c2⟩, ⟨b3, c3⟩⟩ := q'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, fwdMat, forward, fwd11, emb12, emb13, emb23, Matrix.mul_apply,
      Fin.sum_univ_succ] <;> first | (ring_nf; done) | (ring_nf; simp)

theorem reverse_product (q : Triple (Label K)) :
    emb23 (block κ q.2.2) * emb13 (block κ q.2.1) * emb12 (block κ q.1) = revMat κ q := by
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩⟩ := q
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, revMat, reverse, rev11, emb12, emb13, emb23, Matrix.mul_apply,
      Fin.sum_univ_succ] <;> ring

/-- The original local equation says that the two triple products agree. -/
theorem localEquation_iff (q q' : Triple (Label K)) :
    LocalEquation (block κ) q q' ↔ fwdMat κ q' = revMat κ q := by
  rw [LocalEquation, forward_product, reverse_product]

/-- Equal products have equal six entries. -/
theorem forward_eq_reverse {q q' : Triple (Label K)} (h : fwdMat κ q' = revMat κ q) :
    forward κ q' = reverse κ q := by
  have e := fun i j ↦ congrArg (fun M ↦ M i j) h
  ext
  · simpa [fwdMat, revMat] using e 0 1
  · simpa [fwdMat, revMat] using e 0 2
  · simpa [fwdMat, revMat] using e 1 0
  · simpa [fwdMat, revMat] using e 1 2
  · simpa [fwdMat, revMat] using e 2 0
  · simpa [fwdMat, revMat] using e 2 1

variable {κ}

/-- Equal six entries give equal products, when `κ ≠ 0`. -/
theorem fwdMat_eq_revMat (hκ : κ ≠ 0) {q q' : Triple (Label K)}
    (h : forward κ q' = reverse κ q) : fwdMat κ q' = revMat κ q := by
  have h11 : fwd11 κ q' = rev11 κ q := by
    apply mul_left_cancel₀ hκ
    rw [← top_forward, ← top_reverse, h]
  simp only [fwdMat, revMat, h, h11]

variable (κ)

/-- The explicit inverse of `forward` on the guard. -/
def solve (M : Six K) : Triple (Label K) :=
  let b2 := ((κ + M.m32 * M.m23) * M.m13 - M.m23 * M.m12) / κ ^ 2
  let c1 := M.m21 / (b2 * M.m31 + κ)
  (((M.m12 - M.m32 * M.m13) / κ, c1), (b2, M.m31), (M.m23 - b2 * c1, M.m32))

/-- The explicit local map. -/
def localMap (q : Triple (Label K)) : Triple (Label K) := solve κ (reverse κ q)

/-- The explicit inverse local map: `s ∘ localMap ∘ s`. -/
def invMap (q' : Triple (Label K)) : Triple (Label K) := swapTriple (localMap κ (swapTriple q'))

/-- The domain of the local map. -/
def Domain (q : Triple (Label K)) : Prop := (reverse κ q).guard κ ≠ 0

/-- The domain of the inverse local map. -/
def InvDomain (q' : Triple (Label K)) : Prop := Domain κ (swapTriple q')

variable {κ}

theorem guard_eq (hκ : κ ≠ 0) (M : Six K) :
    M.guard κ = κ ^ 2 * (((κ + M.m32 * M.m23) * M.m13 - M.m23 * M.m12) / κ ^ 2 * M.m31 + κ) := by
  simp only [Six.guard]
  field_simp

/-- On the guard, `solve` is a right inverse of `forward`. -/
theorem forward_solve (hκ : κ ≠ 0) {M : Six K} (hM : M.guard κ ≠ 0) :
    forward κ (solve κ M) = M := by
  rw [guard_eq hκ] at hM
  have hD := right_ne_zero_of_mul hM
  set b2 := ((κ + M.m32 * M.m23) * M.m13 - M.m23 * M.m12) / κ ^ 2 with hb2
  have e1 : b2 * (M.m21 / (b2 * M.m31 + κ)) + (M.m23 - b2 * (M.m21 / (b2 * M.m31 + κ))) =
      M.m23 := by ring
  ext <;> simp only [solve, forward] <;> rw [← hb2]
  · rw [e1, hb2]
    field_simp
    ring
  · rw [e1, hb2]
    field_simp
    ring
  · field_simp
  · ring

/-- On the guard, `solve` is a left inverse of `forward`. -/
theorem solve_forward (hκ : κ ≠ 0) (q' : Triple (Label K)) (h : (forward κ q').guard κ ≠ 0) :
    solve κ (forward κ q') = q' := by
  obtain ⟨⟨b1, c1⟩, ⟨b2, c2⟩, ⟨b3, c3⟩⟩ := q'
  have hb2 : ((κ + c3 * (b2 * c1 + b3)) * (b1 * (b2 * c1 + b3) + b2 * κ) -
      (b2 * c1 + b3) * (b1 * (c3 * (b2 * c1 + b3) + κ) + b2 * c3 * κ)) / κ ^ 2 = b2 := by
    field_simp
    ring
  have hg : b2 * c2 + κ ≠ 0 := by
    intro h0
    apply h
    simp only [Six.guard, forward]
    linear_combination κ ^ 2 * h0
  simp only [solve, forward, Prod.mk.injEq]
  rw [hb2]
  refine ⟨⟨?_, ?_⟩, ⟨by simp, by simp⟩, ?_, by simp⟩
  · field_simp
    ring
  · field_simp
  · field_simp
    ring

/-- **Unique output.** -/
theorem local_iff (hκ : κ ≠ 0) (q : Triple (Label K)) (hq : Domain κ q) (q' : Triple (Label K)) :
    LocalEquation (block κ) q q' ↔ q' = localMap κ q := by
  rw [localEquation_iff]
  constructor
  · intro h
    have h6 := forward_eq_reverse κ h
    rw [localMap, ← h6]
    exact (solve_forward hκ q' (h6 ▸ hq)).symm
  · rintro rfl
    exact fwdMat_eq_revMat hκ (forward_solve hκ hq)

/-- On its domain the explicit map solves the local equation. -/
theorem localMap_spec (hκ : κ ≠ 0) (q : Triple (Label K)) (hq : Domain κ q) :
    LocalEquation (block κ) q (localMap κ q) :=
  (local_iff hκ q hq _).mpr rfl

theorem localEquation_swap (q q' : Triple (Label K)) :
    LocalEquation (block κ) q q' ↔ LocalEquation (block κ) (swapTriple q') (swapTriple q) := by
  have hT : (fun l ↦ (block κ l)ᵀ) = fun l ↦ block κ (swap l) := by
    funext l
    rw [block_swap]
  rw [← TGL2BirCurve.localEquation_transpose, hT]
  rfl

/-- **Unique input.** -/
theorem inverse_local_iff (hκ : κ ≠ 0) (q' : Triple (Label K)) (hq' : InvDomain κ q')
    (q : Triple (Label K)) : LocalEquation (block κ) q q' ↔ q = invMap κ q' := by
  rw [localEquation_swap, local_iff hκ _ hq', invMap]
  constructor
  · intro h
    rw [← h, swapTriple_swapTriple]
  · rintro rfl
    rw [swapTriple_swapTriple]

/-! ### The polynomial family -/

/-- The coordinates of a triple. -/
def labelOf {ι : Type*} (x : ι × Fin 2 → K) (i : ι) : Label K := (x (i, 0), x (i, 1))

/-- The triple with coordinates `x`. -/
def coordTriple (x : Fin 3 × Fin 2 → K) : Triple (Label K) :=
  (labelOf x 0, labelOf x 1, labelOf x 2)

omit [Field K] in
theorem mapTriple_tripleOf (x : Fin 3 × Fin 2 → K) :
    mapTriple (pairEquiv K) (tripleOf x) = coordTriple x := rfl

variable (κ)

/-- The guard of the local map as a polynomial in the six input coordinates. -/
noncomputable def guardPoly : MvPolynomial (Fin 3 × Fin 2) K :=
  (reverse (C κ) ((X (0, 0), X (0, 1)), (X (1, 0), X (1, 1)), (X (2, 0), X (2, 1)))).guard (C κ)

/-- The guard of the inverse local map as a polynomial in the six output coordinates. -/
noncomputable def invGuardPoly : MvPolynomial (Fin 3 × Fin 2) K :=
  (reverse (C κ) ((X (0, 1), X (0, 0)), (X (1, 1), X (1, 0)), (X (2, 1), X (2, 0)))).guard (C κ)

theorem eval_guardPoly (x : Fin 3 × Fin 2 → K) :
    eval x (guardPoly κ) = (reverse κ (coordTriple x)).guard κ := by
  simp [guardPoly, coordTriple, labelOf, reverse, Six.guard]

theorem eval_invGuardPoly (x : Fin 3 × Fin 2 → K) :
    eval x (invGuardPoly κ) = (reverse κ (swapTriple (coordTriple x))).guard κ := by
  simp [invGuardPoly, coordTriple, labelOf, reverse, Six.guard, swapTriple, swap]

theorem eval_zero_guardPoly : eval (0 : Fin 3 × Fin 2 → K) (guardPoly κ) = κ ^ 3 := by
  rw [eval_guardPoly]
  simp [coordTriple, labelOf, reverse, Six.guard]

theorem eval_zero_invGuardPoly : eval (0 : Fin 3 × Fin 2 → K) (invGuardPoly κ) = κ ^ 3 := by
  rw [eval_invGuardPoly]
  simp [coordTriple, labelOf, reverse, Six.guard, swapTriple, swap]

variable {κ}

theorem generically_domain (hκ : κ ≠ 0) :
    Generically fun x : Fin 3 × Fin 2 → K ↦ Domain κ (coordTriple x) :=
  ⟨guardPoly κ, fun h ↦ pow_ne_zero 3 hκ (by rw [← eval_zero_guardPoly, h, map_zero]),
    fun x hx ↦ by rwa [eval_guardPoly] at hx⟩

theorem generically_invDomain (hκ : κ ≠ 0) :
    Generically fun x : Fin 3 × Fin 2 → K ↦ InvDomain κ (coordTriple x) :=
  ⟨invGuardPoly κ, fun h ↦ pow_ne_zero 3 hκ (by rw [← eval_zero_invGuardPoly, h, map_zero]),
    fun x hx ↦ by rwa [eval_invGuardPoly] at hx⟩

variable (κ)

/-- The polynomial family `[[κ + b c, b], [c, 1]]` in `b = X 0`, `c = X 1`. -/
noncomputable def polyBlock : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K) :=
  !![C κ + X 0 * X 1, X 0; X 1, 1]

theorem polyBlock_det : (polyBlock κ).det = C κ := by
  simp [polyBlock, Matrix.det_fin_two]

/-- The polynomial family evaluates to `block κ`. -/
theorem evalBlock_polyBlock (v : Fin 2 → K) :
    evalBlock (polyBlock κ) v = block κ (pairEquiv K v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [evalBlock, polyBlock, block]

/-- The explicit local map on labels `Fin 2 → K`. -/
def polyMap : Triple (Fin 2 → K) → Triple (Fin 2 → K) := conjMap (pairEquiv K) (localMap κ)

/-- The explicit inverse local map on labels `Fin 2 → K`. -/
def polyInvMap : Triple (Fin 2 → K) → Triple (Fin 2 → K) := conjMap (pairEquiv K) (invMap κ)

theorem localEquation_poly_iff (q q' : Triple (Fin 2 → K)) :
    LocalEquation (evalBlock (polyBlock κ)) q q' ↔
      LocalEquation (block κ) (mapTriple (pairEquiv K) q) (mapTriple (pairEquiv K) q') := by
  simp only [LocalEquation, evalBlock_polyBlock, mapTriple]

variable {κ}

/-- **Generic unique output.** -/
theorem generically_poly_local_iff (hκ : κ ≠ 0) :
    Generically fun y : Fin 3 × Fin 2 → K ↦
      ∀ q', LocalEquation (evalBlock (polyBlock κ)) (tripleOf y) q' ↔
        q' = polyMap κ (tripleOf y) :=
  (generically_domain hκ).mono fun y hy q' ↦ by
    rw [localEquation_poly_iff, polyMap, eq_conjMap_iff]
    exact local_iff hκ _ hy _

/-- **Generic unique input.** -/
theorem generically_poly_inverse_local_iff (hκ : κ ≠ 0) :
    Generically fun y : Fin 3 × Fin 2 → K ↦
      ∀ q, LocalEquation (evalBlock (polyBlock κ)) q (tripleOf y) ↔
        q = polyInvMap κ (tripleOf y) :=
  (generically_invDomain hκ).mono fun y hy q ↦ by
    rw [localEquation_poly_iff, polyInvMap, eq_conjMap_iff]
    exact inverse_local_iff hκ _ hy _

/-! ### Dominance of the step maps -/

/-- The six entries as a triple of labels. -/
def enc (M : Six K) : Triple (Fin 2 → K) := (![M.m12, M.m13], ![M.m21, M.m23], ![M.m31, M.m32])

/-- A triple of labels read as six entries. -/
def dec (y : Triple (Fin 2 → K)) : Six K :=
  ⟨y.1 0, y.1 1, y.2.1 0, y.2.1 1, y.2.2 0, y.2.2 1⟩

omit [Field K] in
theorem enc_dec (y : Triple (Fin 2 → K)) : enc (dec y) = y := by
  obtain ⟨a, b, c⟩ := y
  simp only [enc, dec, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> rfl

variable (κ)

/-- The six entries of the forward product, as a triple map. -/
def fwdL (q' : Triple (Fin 2 → K)) : Triple (Fin 2 → K) :=
  enc (forward κ (mapTriple (pairEquiv K) q'))

/-- The six entries of the reverse product, as a triple map. -/
def revG (q : Triple (Fin 2 → K)) : Triple (Fin 2 → K) :=
  enc (reverse κ (mapTriple (pairEquiv K) q))

/-- A right inverse of `fwdL` on the guard. -/
def psiInv (y : Triple (Fin 2 → K)) : Triple (Fin 2 → K) :=
  mapTriple (pairEquiv K).symm (solve κ (dec y))

variable {κ}

theorem fwdL_psiInv (hκ : κ ≠ 0) (y : Triple (Fin 2 → K)) (h : (dec y).guard κ ≠ 0) :
    fwdL κ (psiInv κ y) = y := by
  have e : mapTriple (pairEquiv K) (mapTriple (pairEquiv K).symm (solve κ (dec y))) =
      solve κ (dec y) := by
    simp only [mapTriple, Equiv.apply_symm_apply]
  rw [fwdL, psiInv, e, forward_solve hκ h, enc_dec]

theorem fwdL_eq_revG {q q' : Triple (Fin 2 → K)}
    (h : LocalEquation (evalBlock (polyBlock κ)) q q') : fwdL κ q' = revG κ q := by
  rw [localEquation_poly_iff, localEquation_iff] at h
  rw [fwdL, revG, forward_eq_reverse κ h]

variable (κ)

/-- The guard of `solve`, as a polynomial in the six entries. -/
noncomputable def entryGuardPoly : MvPolynomial (Fin 3 × Fin 2) K :=
  Six.guard (C κ) ⟨X (0, 0), X (0, 1), X (1, 0), X (1, 1), X (2, 0), X (2, 1)⟩

theorem eval_entryGuardPoly (y : Fin 3 × Fin 2 → K) :
    eval y (entryGuardPoly κ) = (dec (tripleOf y)).guard κ := by
  simp [entryGuardPoly, dec, tripleOf, Six.guard]

/-- Close `RatOn 1 (fun x ↦ e x)` for a polynomial expression `e` in the coordinates. -/
local macro "rat_on" : tactic =>
  `(tactic| repeat (first
    | exact RatOn.const _
    | exact RatOn.coord _
    | apply RatOn.add
    | apply RatOn.sub
    | apply RatOn.mul
    | apply RatOn.neg))

theorem ratOn_fwdL (i j k : Fin 6) (p : Fin 6 × Fin 2) :
    RatOn (1 : MvPolynomial (Fin 6 × Fin 2) K) fun x ↦
      TGL2BirCurveGeneric.stepC (fwdL κ) i j k x p := by
  refine TGL2BirCurveFinal.ratOn_stepC _ i j k (fun l ↦ ?_) (fun l ↦ ?_) (fun l ↦ ?_) p <;>
    fin_cases l <;>
    simp only [fwdL, enc, forward, mapTriple, readTriple, stateOf, pairEquiv_apply,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    rat_on

theorem ratOn_revG (i j k : Fin 6) (p : Fin 6 × Fin 2) :
    RatOn (1 : MvPolynomial (Fin 6 × Fin 2) K) fun x ↦
      TGL2BirCurveGeneric.stepC (revG κ) i j k x p := by
  refine TGL2BirCurveFinal.ratOn_stepC _ i j k (fun l ↦ ?_) (fun l ↦ ?_) (fun l ↦ ?_) p <;>
    fin_cases l <;>
    simp only [revG, enc, reverse, mapTriple, readTriple, stateOf, pairEquiv_apply,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    rat_on

variable {κ}

theorem generically_psiInv (hκ : κ ≠ 0) :
    Generically fun y : Fin 3 × Fin 2 → K ↦ fwdL κ (psiInv κ (tripleOf y)) = tripleOf y := by
  have hne : entryGuardPoly κ ≠ 0 := by
    intro h
    have he := congrArg (eval (0 : Fin 3 × Fin 2 → K)) h
    rw [eval_entryGuardPoly, map_zero] at he
    simp [dec, tripleOf, Six.guard] at he
    exact hκ he
  exact ⟨entryGuardPoly κ, hne, fun y hy ↦
    fwdL_psiInv hκ _ (by rwa [eval_entryGuardPoly] at hy)⟩

/-- **Dominant steps.** -/
theorem dominantSteps [Infinite K] (hκ : κ ≠ 0) :
    DominantSteps (polyMap κ) ∧ DominantSteps (polyInvMap κ) :=
  TGL2BirCurveFinal.dominantSteps_pair (evalBlock (polyBlock κ)) (Λ := fwdL κ) (Γ := revG κ)
    (Ψ := psiInv κ) (fun _ _ h ↦ fwdL_eq_revG h) (fun i j k p ↦ ratOn_fwdL κ i j k p)
    (fun i j k p ↦ ratOn_revG κ i j k p) (generically_psiInv hκ)
    ((generically_poly_local_iff hκ).mono fun _ hy ↦ (hy _).mpr rfl)
    ((generically_poly_inverse_local_iff hκ).mono fun _ hy ↦ (hy _).mpr rfl)

/-! ### Rigidity and the tetrahedron equation -/

/-- The family is right rigid at every label: `d = 1` forces `β = 1`, `det = κ` forces `α = 1`. -/
theorem rightRigidAt (hκ : κ ≠ 0) (p : Fin 2 → K) : RightRigidAt (evalBlock (polyBlock κ)) p := by
  intro y α β h
  rw [evalBlock_polyBlock, evalBlock_polyBlock] at h
  have h11 := congrArg (fun M ↦ M 1 1) h
  have hdet := congrArg Matrix.det h
  simp only [GaugeClass.mul_dg_apply_one] at h11
  simp only [block, of_apply, cons_val', cons_val_one, empty_val', cons_val_fin_one] at h11
  rw [Matrix.det_mul, block_det, block_det, GaugeClass.det_dg] at hdet
  have hb : (β : K) = 1 := by simpa using h11.symm
  have ha : (α : K) = 1 := by
    rw [hb, mul_one] at hdet
    exact (mul_eq_left₀ hκ).mp hdet.symm
  exact ⟨Units.val_eq_one.mp ha, Units.val_eq_one.mp hb⟩

theorem genericallyRightRigid (hκ : κ ≠ 0) : GenericallyRightRigid (polyBlock κ) :=
  ⟨1, one_ne_zero, fun p _ ↦ rightRigidAt hκ p⟩

/-- **The tetrahedron equation at a generic state.** -/
theorem generically_tetrahedron [Infinite K] (hκ : κ ≠ 0) :
    Generically fun x : Fin 6 × Fin 2 → K ↦
      leftPath (polyMap κ) (stateOf x) = rightPath (polyMap κ) (stateOf x) :=
  GaugeClass3.generically_tetrahedron_of_rightRigid_poly (polyBlock κ) (dominantSteps hκ).1
    (generically_poly_local_iff hκ) (by rw [polyBlock_det]; exact C_ne_zero.mpr hκ)
    (by
      intro h
      have he := congrArg (eval (0 : Fin 2 → K)) h
      simp [polyBlock] at he
      exact hκ he)
    (by simp [polyBlock]) (genericallyRightRigid hκ)

/-- **The leaf is a birational tetrahedron family.** Over every infinite field, for every
`κ ≠ 0`, the polynomial family `[[κ + b c, b], [c, 1]]` on `𝔸²` has constant determinant `κ`,
generically one output `polyMap κ` for each input and one input `polyInvMap κ` for each output,
and `polyMap κ` satisfies the tetrahedron equation at a generic state. -/
theorem leaf_birational_tetrahedron [Infinite K] (hκ : κ ≠ 0) :
    (polyBlock κ).det = C κ ∧
    (Generically fun y : Fin 3 × Fin 2 → K ↦
      ∀ q', LocalEquation (evalBlock (polyBlock κ)) (tripleOf y) q' ↔
        q' = polyMap κ (tripleOf y)) ∧
    (Generically fun y : Fin 3 × Fin 2 → K ↦
      ∀ q, LocalEquation (evalBlock (polyBlock κ)) q (tripleOf y) ↔
        q = polyInvMap κ (tripleOf y)) ∧
    (Generically fun x : Fin 6 × Fin 2 → K ↦
      leftPath (polyMap κ) (stateOf x) = rightPath (polyMap κ) (stateOf x)) :=
  ⟨polyBlock_det κ, generically_poly_local_iff hκ, generically_poly_inverse_local_iff hκ,
    generically_tetrahedron hκ⟩

end IntegrableSystems.Simplex.QuickOpen.Leaf
