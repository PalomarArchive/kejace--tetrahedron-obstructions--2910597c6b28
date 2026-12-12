module

public import IntegrableSystems.Simplex.TGL2BirCurve.Curves
public import IntegrableSystems.Simplex.TGL2Birational.Claim

/-!
# The affine hyperplane `[[b + c + 1, b], [c, d]]`: the local correspondence is not birational

The label variety is `X = K³` with coordinates `(b, c, d)`, and the shared block is

    A(b, c, d) = [[b + c + 1, b], [c, d]],

the affine hyperplane `a = b + c + 1` of `2 × 2` matrices. For the linear hyperplane `a = b + c`
(`TGL2Birational/Family.lean`) the original local equation

    A₁₂(u) A₁₃(v) A₂₃(w) = A₂₃(z) A₁₃(y) A₁₂(x)          (q = (x, y, z), q' = (u, v, w))

has one output for generic input and one input for generic output. For the affine hyperplane it
has neither: every output of a generic input has a second, different output, and every input of
a generic output has a second, different input.

The reason is that the torus fibre

    A₁ ↦ A₁ diag(λ, μ),   A₂ ↦ diag(1/λ, 1) A₂ diag(1, ν),   A₃ ↦ diag(1/μ, 1/ν) A₃

of the product map meets the affine hyperplane in two points. The second point is the companion
output `tau q'`, an explicit rational involution of `X³` that preserves the forward product
(`forward_tau`, `fwdMat_tau`) and differs from `q'` when `dPoly ≠ 0` (`tau_ne`).

The nondegeneracy conditions of `tau` are conditions on the product: with `M = forward q'`,

    relN M = -b₁ d₂ δ₃,  relS M = (b₁ + 1) a₂,  relP M = b₂ δ₁ δ₃,  m₃₁ + 1 = c₂ + 1,
    m₃₂ = d₂ c₃,  relH M = (c₃ + 1) a₂ δ₁,  relW M = W,  relL M = L d₂ δ₁ δ₃,
    disc M = (d₂ a₂ δ₁ δ₃ Δ)²,

where `δᵢ = -det A(uᵢ)`, `W = wPoly`, `L = lPoly`, `Δ = dPoly`, and `disc M = B² - 4AC` is the
discriminant of the quadratic `A X² + B X + C` over the entries of `M` whose roots are the two
values of `c₃`. So `bad M ≠ 0` at `M = reverse q` gives a second output for every output of `q`.

Main results, over every field `K` of characteristic zero (`Generically` as in
`TGL2Algebraic/Generic.lean`; the characteristic is used only to evaluate `bad` at one point):

* `generically_second_output`: for generic input, every output has a second, different output;
* `generically_second_input`: for generic output, every input has a second, different input;
* `not_generically_unique_output`, `not_generically_unique_input`: no map `R` gives the unique
  output (input) at a generic input (output);
* `not_birational`: the same for the polynomial family `polyBlock` with labels `Fin 3 → K`, in
  the form of the two hypotheses of `TGL2Birational.BirationalClaim K 3`; both fail.

The transposed block is `A(c, b, d)`, so the input statements follow from the output statements
(`localEquation_swap`).

The identities were found with sympy and Singular (`scripts/cas/quick_open/aff_check.py`,
`aff_rel.py`, `aff_disc.py`, `aff_test.py`); every statement here is proved in Lean.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.QuickOpen.HyperplaneAffine

open MvPolynomial Matrix
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic (Generically evalBlock tripleOf mapTriple
  tripleEquiv tripleEquiv_apply)
open IntegrableSystems.Simplex.TGL2Birational (Label Entries swap swapTriple labelOf coordTriple
  coordPolys)

section Polynomial

variable {R : Type*} [CommRing R]

/-- The entries of `A₁₂(u) A₁₃(v) A₂₃(w)`. -/
def forward : Triple (Label R) → Entries R
  | ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3)) =>
    { m11 := (b1 + c1 + 1) * (b2 + c2 + 1)
      m12 := b1 * (b3 + c3 + 1) + (b1 + c1 + 1) * b2 * c3
      m13 := b1 * b3 + (b1 + c1 + 1) * b2 * d3
      m21 := c1 * (b2 + c2 + 1)
      m22 := d1 * (b3 + c3 + 1) + c1 * b2 * c3
      m23 := d1 * b3 + c1 * b2 * d3
      m31 := c2
      m32 := d2 * c3
      m33 := d2 * d3 }

/-- The entries of `A₂₃(z) A₁₃(y) A₁₂(x)`. -/
def reverse : Triple (Label R) → Entries R
  | ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3)) =>
    { m11 := (b2 + c2 + 1) * (b1 + c1 + 1)
      m12 := (b2 + c2 + 1) * b1
      m13 := b2
      m21 := b3 * c2 * (b1 + c1 + 1) + (b3 + c3 + 1) * c1
      m22 := b3 * c2 * b1 + (b3 + c3 + 1) * d1
      m23 := b3 * d2
      m31 := d3 * c2 * (b1 + c1 + 1) + c3 * c1
      m32 := d3 * c2 * b1 + c3 * d1
      m33 := d3 * d2 }

/-- Minus the determinant of a block: `b c - b d - c d - d`. -/
def nd (l : Label R) : R := l.1 * l.2.1 - l.1 * l.2.2 - l.2.1 * l.2.2 - l.2.2

/-- `W = b₁ b₂ + b₁ c₂ + b₁ + b₂`. -/
def wPoly (b1 b2 c2 : R) : R := b1 * b2 + b1 * c2 + b1 + b2

/-- `L = (c₃ + 1) W + c₂ + 1`. -/
def lPoly (b1 b2 c2 c3 : R) : R := (c3 + 1) * wPoly b1 b2 c2 + c2 + 1

/-- `Δ = c₃ (c₂ + 1) b₁ + (c₃ + 1) (b₁ + 1) b₂`: the companion output differs from the output
when `Δ ≠ 0`. -/
def dPoly (b1 b2 c2 c3 : R) : R := c3 * (c2 + 1) * b1 + (c3 + 1) * (b1 + 1) * b2

/-- The common factor `d₂ a₂ δ₁ δ₃` of the three coefficients of the quadratic for `c₃`. -/
def kPoly : Triple (Label R) → R
  | (l1, (b2, c2, d2), l3) => d2 * (b2 + c2 + 1) * nd l1 * nd l3

/-! ### Polynomials in the nine entries of the product -/

/-- The minor on rows `1, 3` and columns `2, 3`. -/
def relN (M : Entries R) : R := M.m12 * M.m33 - M.m13 * M.m32

/-- The difference of the first two entries of the first column. -/
def relS (M : Entries R) : R := M.m11 - M.m21

/-- Minus the upper-right `2 × 2` minor. -/
def relP (M : Entries R) : R := M.m13 * M.m22 - M.m12 * M.m23

/-- Minus the `2 × 2` determinant of rows `1, 2` of the columns `e₁` and `e₂ - e₃`. -/
def relH (M : Entries R) : R :=
  M.m12 * M.m21 - M.m13 * M.m21 - M.m11 * M.m22 + M.m11 * M.m23

/-- `m₁₁ - m₂₁ - m₃₁ - 1`. -/
def relW (M : Entries R) : R := M.m11 - M.m21 - M.m31 - 1

/-- A polynomial that restricts to `L d₂ δ₁ δ₃` on products. -/
def relL (M : Entries R) : R :=
  M.m12 * M.m13 * M.m21 * M.m32 - M.m13 ^ 2 * M.m21 * M.m32 - M.m11 * M.m13 * M.m22 * M.m32 +
    M.m11 * M.m13 * M.m23 * M.m32 - M.m12 ^ 2 * M.m21 * M.m33 + M.m12 * M.m13 * M.m21 * M.m33 +
    M.m11 * M.m12 * M.m22 * M.m33 - M.m11 * M.m12 * M.m23 * M.m33 + M.m13 * M.m21 * M.m32 +
    M.m13 * M.m22 * M.m32 - M.m11 * M.m23 * M.m32 - M.m12 * M.m23 * M.m32 -
    M.m12 * M.m21 * M.m33 + M.m11 * M.m22 * M.m33

/-- The leading coefficient of the quadratic `A X² + B X + C` satisfied by `c₃`. -/
def discA (M : Entries R) : R :=
  (M.m11 - M.m21 - M.m31 - 1) *
    (M.m11 * M.m22 * M.m33 - M.m11 * M.m23 * M.m32 - M.m12 * M.m21 * M.m33 +
      M.m13 * M.m21 * M.m32)

/-- The middle coefficient of the quadratic `A X² + B X + C` satisfied by `c₃`. -/
def discB (M : Entries R) : R :=
  M.m11^2*M.m22*M.m33 - M.m11^2*M.m23*M.m32 - M.m11*M.m12*M.m21*M.m33 -
    M.m11*M.m12*M.m22*M.m31*M.m33 - M.m11*M.m12*M.m22*M.m33 + M.m11*M.m12*M.m23*M.m31*M.m33 +
    M.m11*M.m12*M.m23*M.m32 + M.m11*M.m12*M.m23*M.m33 + M.m11*M.m13*M.m21*M.m32 +
    M.m11*M.m13*M.m22*M.m31*M.m32 - M.m11*M.m13*M.m23*M.m31*M.m32 - M.m11*M.m13*M.m23*M.m32 -
    M.m11*M.m21*M.m22*M.m33 + M.m11*M.m21*M.m23*M.m32 - M.m11*M.m22*M.m31*M.m33 -
    M.m11*M.m22*M.m33 + M.m11*M.m23*M.m31*M.m32 + M.m11*M.m23*M.m32 +
    M.m12^2*M.m21*M.m31*M.m33 + M.m12^2*M.m21*M.m33 - M.m12*M.m13*M.m21*M.m31*M.m32 -
    M.m12*M.m13*M.m21*M.m31*M.m33 - M.m12*M.m13*M.m21*M.m32 - M.m12*M.m13*M.m21*M.m33 +
    M.m12*M.m21^2*M.m33 - M.m12*M.m21*M.m23*M.m32 + M.m12*M.m21*M.m31*M.m33 +
    M.m12*M.m21*M.m33 + M.m13^2*M.m21*M.m31*M.m32 + M.m13^2*M.m21*M.m32 -
    M.m13*M.m21^2*M.m32 + M.m13*M.m21*M.m22*M.m32 - M.m13*M.m21*M.m31*M.m32 -
    M.m13*M.m21*M.m32

/-- The constant coefficient of the quadratic `A X² + B X + C` satisfied by `c₃`. -/
def discC (M : Entries R) : R :=
  M.m32 * (M.m11 - M.m21) * (M.m12 * M.m23 - M.m13 * M.m22)

/-- The discriminant `B² - 4AC`. -/
def disc (M : Entries R) : R := discB M ^ 2 - 4 * discA M * discC M

/-- The polynomial in the nine entries whose nonvanishing gives a second output. -/
def bad (M : Entries R) : R :=
  relN M * relS M * relP M * (M.m31 + 1) * M.m32 * relH M * relW M * relL M * disc M

variable (b1 c1 d1 b2 c2 d2 b3 c3 d3 : R)

theorem relN_forward :
    relN (forward ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3))) =
      -(b1 * (d2 * nd (b3, c3, d3))) := by
  simp only [relN, forward, nd]
  ring

theorem relS_forward :
    relS (forward ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3))) = (b1 + 1) * (b2 + c2 + 1) := by
  simp only [relS, forward]
  ring

theorem relP_forward :
    relP (forward ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3))) =
      b2 * (nd (b1, c1, d1) * nd (b3, c3, d3)) := by
  simp only [relP, forward, nd]
  ring

theorem relH_forward :
    relH (forward ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3))) =
      (c3 + 1) * ((b2 + c2 + 1) * nd (b1, c1, d1)) := by
  simp only [relH, forward, nd]
  ring

theorem relW_forward :
    relW (forward ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3))) = wPoly b1 b2 c2 := by
  simp only [relW, forward, wPoly]
  ring

theorem relL_forward :
    relL (forward ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3))) =
      lPoly b1 b2 c2 c3 * (d2 * nd (b1, c1, d1) * nd (b3, c3, d3)) := by
  simp only [relL, forward, nd, lPoly, wPoly]
  ring

theorem discA_forward :
    discA (forward ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3))) =
      kPoly ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3)) * wPoly b1 b2 c2 := by
  simp only [discA, forward, kPoly, nd, wPoly]
  ring

theorem discB_forward :
    discB (forward ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3))) =
      -(kPoly ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3)) *
        (dPoly b1 b2 c2 c3 - 2 * (b2 * (b1 + 1)))) := by
  simp only [discB, forward, kPoly, nd, dPoly]
  ring

theorem discC_forward :
    discC (forward ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3))) =
      -(kPoly ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3)) * (b2 * c3 * (b1 + 1))) := by
  simp only [discC, forward, kPoly, nd]
  ring

/-- On products the discriminant is a square: `disc = (d₂ a₂ δ₁ δ₃ Δ)²`. -/
theorem disc_forward :
    disc (forward ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3))) =
      (kPoly ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3)) * dPoly b1 b2 c2 c3) ^ 2 := by
  rw [disc, discA_forward, discB_forward, discC_forward]
  simp only [dPoly, wPoly]
  ring

end Polynomial

variable {K : Type*} [Field K]

/-- The block `[[b + c + 1, b], [c, d]]`. -/
def block (l : Label K) : Matrix (Fin 2) (Fin 2) K :=
  !![l.1 + l.2.1 + 1, l.1; l.2.1, l.2.2]

theorem block_det (l : Label K) : (block l).det = -nd l := by
  simp only [block, Matrix.det_fin_two_of, nd]
  ring

/-- The family is closed under transposition. -/
theorem block_swap (l : Label K) : block (swap l) = (block l)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block, swap, add_comm]

/-- The `3 × 3` matrix with given entries. -/
def toMatrix (M : Entries K) : Matrix (Fin 3) (Fin 3) K :=
  !![M.m11, M.m12, M.m13; M.m21, M.m22, M.m23; M.m31, M.m32, M.m33]

omit [Field K] in
theorem toMatrix_injective : Function.Injective (toMatrix : Entries K → _) := by
  intro M M' h
  have e := fun i j ↦ congrArg (fun A : Matrix (Fin 3) (Fin 3) K ↦ A i j) h
  ext
  · simpa [toMatrix] using e 0 0
  · simpa [toMatrix] using e 0 1
  · simpa [toMatrix] using e 0 2
  · simpa [toMatrix] using e 1 0
  · simpa [toMatrix] using e 1 1
  · simpa [toMatrix] using e 1 2
  · simpa [toMatrix] using e 2 0
  · simpa [toMatrix] using e 2 1
  · simpa [toMatrix] using e 2 2

/-- The full forward product. -/
def fwdMat (q' : Triple (Label K)) : Matrix (Fin 3) (Fin 3) K := toMatrix (forward q')

/-- The full reverse product. -/
def revMat (q : Triple (Label K)) : Matrix (Fin 3) (Fin 3) K := toMatrix (reverse q)

theorem forward_product (q' : Triple (Label K)) :
    emb12 (block q'.1) * emb13 (block q'.2.1) * emb23 (block q'.2.2) = fwdMat q' := by
  obtain ⟨⟨b1, c1, d1⟩, ⟨b2, c2, d2⟩, ⟨b3, c3, d3⟩⟩ := q'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, fwdMat, toMatrix, forward, emb12, emb13, emb23, Matrix.mul_apply,
      Fin.sum_univ_succ]

theorem reverse_product (q : Triple (Label K)) :
    emb23 (block q.2.2) * emb13 (block q.2.1) * emb12 (block q.1) = revMat q := by
  obtain ⟨⟨b1, c1, d1⟩, ⟨b2, c2, d2⟩, ⟨b3, c3, d3⟩⟩ := q
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, revMat, toMatrix, reverse, emb12, emb13, emb23, Matrix.mul_apply,
      Fin.sum_univ_succ]

/-- The original local equation says that the two triple products agree. -/
theorem localEquation_iff_mat (q q' : Triple (Label K)) :
    LocalEquation block q q' ↔ fwdMat q' = revMat q := by
  rw [LocalEquation, forward_product, reverse_product]

/-- The original local equation says that the two triple products have the same nine
entries. -/
theorem localEquation_iff (q q' : Triple (Label K)) :
    LocalEquation block q q' ↔ forward q' = reverse q :=
  (localEquation_iff_mat q q').trans toMatrix_injective.eq_iff

/-- Transposition exchanges the input and the output of the local equation. -/
theorem localEquation_swap (q q' : Triple (Label K)) :
    LocalEquation block q q' ↔ LocalEquation block (swapTriple q') (swapTriple q) := by
  have hT : (fun l : Label K ↦ (block l)ᵀ) = fun l ↦ block (swap l) := by
    funext l
    rw [block_swap]
  rw [← TGL2BirCurve.localEquation_transpose, hT]
  rfl

/-! ### The companion output -/

/-- The companion output: the second point of the torus fibre of `q'` on the affine
hyperplane. With `ε = Δ / ((b₁ + 1) (c₂ + 1))` it is the action of `λ = 1 + ε`,
`μ = 1 + ε (b₁ + 1) / b₁`, `ν = 1 - ε (c₂ + 1) / b₂`. -/
def tau : Triple (Label K) → Triple (Label K)
  | ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3)) =>
    (((c3 + 1) * wPoly b1 b2 c2 / (c2 + 1),
        c1 * lPoly b1 b2 c2 c3 / ((b1 + 1) * (c2 + 1)),
        d1 * (c3 + 1) * wPoly b1 b2 c2 / (b1 * (c2 + 1))),
      (-(c3 * (c2 + 1) * wPoly b1 b2 c2) / lPoly b1 b2 c2 c3,
        c2,
        -(c3 * d2 * wPoly b1 b2 c2) / (b2 * (b1 + 1))),
      (b1 * b3 * (c2 + 1) / ((c3 + 1) * wPoly b1 b2 c2),
        -(b2 * (b1 + 1)) / wPoly b1 b2 c2,
        -(b2 * d3 * (b1 + 1)) / (c3 * wPoly b1 b2 c2)))

section Tau

variable (b1 c1 d1 b2 c2 d2 b3 c3 d3 : K)

/-- The companion output has the same forward product. -/
theorem forward_tau (hb1 : b1 ≠ 0) (hb1' : b1 + 1 ≠ 0) (hb2 : b2 ≠ 0) (hc2 : c2 + 1 ≠ 0)
    (hc3 : c3 ≠ 0) (hc3' : c3 + 1 ≠ 0) (hW : wPoly b1 b2 c2 ≠ 0) (hL : lPoly b1 b2 c2 c3 ≠ 0) :
    forward (tau ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3))) =
      forward ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3)) := by
  ext <;> simp only [tau, forward] <;> field_simp <;> simp only [lPoly, wPoly] <;> ring

/-- The companion output has the same forward product, as a matrix identity. -/
theorem fwdMat_tau (hb1 : b1 ≠ 0) (hb1' : b1 + 1 ≠ 0) (hb2 : b2 ≠ 0) (hc2 : c2 + 1 ≠ 0)
    (hc3 : c3 ≠ 0) (hc3' : c3 + 1 ≠ 0) (hW : wPoly b1 b2 c2 ≠ 0) (hL : lPoly b1 b2 c2 c3 ≠ 0) :
    fwdMat (tau ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3))) =
      fwdMat ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3)) := by
  rw [fwdMat, forward_tau b1 c1 d1 b2 c2 d2 b3 c3 d3 hb1 hb1' hb2 hc2 hc3 hc3' hW hL, fwdMat]

/-- The companion output is a different output when `Δ ≠ 0`: its first coordinate is
`b₁ + Δ / (c₂ + 1)`. -/
theorem tau_ne (hc2 : c2 + 1 ≠ 0) (hΔ : dPoly b1 b2 c2 c3 ≠ 0) :
    tau ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3)) ≠
      ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3)) := by
  intro h
  have h1 : (c3 + 1) * wPoly b1 b2 c2 / (c2 + 1) = b1 :=
    congrArg (fun t : Triple (Label K) ↦ t.1.1) h
  rw [div_eq_iff hc2] at h1
  apply hΔ
  simp only [wPoly] at h1
  simp only [dPoly]
  linear_combination h1

/-- The conditions on the product give all nondegeneracy conditions of the companion
output. -/
theorem nondegenerate_of_bad
    (h : bad (forward ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3))) ≠ 0) :
    b1 ≠ 0 ∧ b1 + 1 ≠ 0 ∧ b2 ≠ 0 ∧ c2 + 1 ≠ 0 ∧ c3 ≠ 0 ∧ c3 + 1 ≠ 0 ∧ wPoly b1 b2 c2 ≠ 0 ∧
      lPoly b1 b2 c2 c3 ≠ 0 ∧ dPoly b1 b2 c2 c3 ≠ 0 := by
  simp only [bad, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hN, hS⟩, hP⟩, h31⟩, h32⟩, hH⟩, hW⟩, hL⟩, hd⟩ := h
  rw [relN_forward] at hN
  rw [relS_forward] at hS
  rw [relP_forward] at hP
  rw [relH_forward] at hH
  rw [relW_forward] at hW
  rw [relL_forward] at hL
  rw [disc_forward] at hd
  have h31' : c2 + 1 ≠ 0 := h31
  have h32' : d2 * c3 ≠ 0 := h32
  refine ⟨left_ne_zero_of_mul (neg_ne_zero.mp hN), left_ne_zero_of_mul hS,
    left_ne_zero_of_mul hP, h31', right_ne_zero_of_mul h32', left_ne_zero_of_mul hH, hW,
    left_ne_zero_of_mul hL, fun h0 ↦ hd ?_⟩
  rw [h0, mul_zero]
  exact zero_pow two_ne_zero

end Tau

/-- **A second output.** If `bad` does not vanish at the reverse product of the input `q`, then
for every output `q'` the companion `tau q'` is an output of `q` different from `q'`. -/
theorem second_output (q q' : Triple (Label K)) (hq : bad (reverse q) ≠ 0)
    (h : LocalEquation block q q') : LocalEquation block q (tau q') ∧ tau q' ≠ q' := by
  rw [localEquation_iff] at h ⊢
  obtain ⟨⟨b1, c1, d1⟩, ⟨b2, c2, d2⟩, ⟨b3, c3, d3⟩⟩ := q'
  rw [← h] at hq
  obtain ⟨hb1, hb1', hb2, hc2, hc3, hc3', hW, hL, hΔ⟩ :=
    nondegenerate_of_bad b1 c1 d1 b2 c2 d2 b3 c3 d3 hq
  exact ⟨(forward_tau b1 c1 d1 b2 c2 d2 b3 c3 d3 hb1 hb1' hb2 hc2 hc3 hc3' hW hL).trans h,
    tau_ne b1 c1 d1 b2 c2 d2 b3 c3 d3 hc2 hΔ⟩

/-- **A second input.** If `bad` does not vanish at the reverse product of the transposed output,
then for every input `q` the transposed companion is an input of `q'` different from `q`. -/
theorem second_input (q q' : Triple (Label K)) (hq' : bad (reverse (swapTriple q')) ≠ 0)
    (h : LocalEquation block q q') :
    LocalEquation block (swapTriple (tau (swapTriple q))) q' ∧
      swapTriple (tau (swapTriple q)) ≠ q := by
  rw [localEquation_swap] at h
  obtain ⟨h1, h2⟩ := second_output _ _ hq' h
  exact ⟨(localEquation_swap _ _).mpr h1, fun he ↦ h2 (congrArg swapTriple he)⟩

/-! ### Generic inputs and outputs -/

/-- The guard of `second_output` as a polynomial in the nine input coordinates. -/
noncomputable def badPoly : MvPolynomial (Fin 3 × Fin 3) K := bad (reverse coordPolys)

/-- The guard of `second_input` as a polynomial in the nine output coordinates. -/
noncomputable def invBadPoly : MvPolynomial (Fin 3 × Fin 3) K :=
  bad (reverse (swapTriple coordPolys))

theorem eval_badPoly (x : Fin 3 × Fin 3 → K) :
    eval x badPoly = bad (reverse (coordTriple x)) := by
  simp [badPoly, coordPolys, coordTriple, labelOf, reverse, bad, relN, relS, relP, relH, relW,
    relL, disc, discA, discB, discC]

theorem eval_invBadPoly (x : Fin 3 × Fin 3 → K) :
    eval x invBadPoly = bad (reverse (swapTriple (coordTriple x))) := by
  simp [invBadPoly, coordPolys, coordTriple, labelOf, swapTriple, swap, reverse, bad, relN,
    relS, relP, relH, relW, relL, disc, discA, discB, discC]

/-- A test input: the labels `(1, 2, 3), (-1, 2, 5), (3, -2, 7)`. -/
def testPoint : Fin 3 × Fin 3 → K := fun i ↦
  (![![1, 2, 3], ![-1, 2, 5], ![3, -2, 7]] : Fin 3 → Fin 3 → K) i.1 i.2

/-- A test output: the transposed labels `(2, 1, 3), (2, -1, 5), (-2, 3, 7)`. -/
def invTestPoint : Fin 3 × Fin 3 → K := fun i ↦
  (![![2, 1, 3], ![2, -1, 5], ![-2, 3, 7]] : Fin 3 → Fin 3 → K) i.1 i.2

/-- The reverse product of the test input. -/
def testEntries : Entries K := ⟨8, 2, -1, 28, 12, 15, 52, 8, 35⟩

theorem reverse_testPoint : reverse (coordTriple (testPoint (K := K))) = testEntries := by
  ext <;> norm_num [testPoint, coordTriple, labelOf, reverse, testEntries]

theorem reverse_invTestPoint :
    reverse (swapTriple (coordTriple (invTestPoint (K := K)))) = testEntries := by
  ext <;> norm_num [invTestPoint, coordTriple, labelOf, swapTriple, swap, reverse, testEntries]

/-- In characteristic zero `bad` does not vanish at the test product: the nine factors are
`78, -20, -42, 53, 8, 108, -73, -8544, 179338588416`. -/
theorem bad_testEntries [CharZero K] : bad (testEntries : Entries K) ≠ 0 := by
  norm_num [bad, relN, relS, relP, relH, relW, relL, disc, discA, discB, discC, testEntries]

theorem badPoly_ne_zero [CharZero K] : (badPoly : MvPolynomial (Fin 3 × Fin 3) K) ≠ 0 := by
  intro h
  have he := congrArg (eval (testPoint (K := K))) h
  rw [eval_badPoly, map_zero, reverse_testPoint] at he
  exact bad_testEntries he

theorem invBadPoly_ne_zero [CharZero K] :
    (invBadPoly : MvPolynomial (Fin 3 × Fin 3) K) ≠ 0 := by
  intro h
  have he := congrArg (eval (invTestPoint (K := K))) h
  rw [eval_invBadPoly, map_zero, reverse_invTestPoint] at he
  exact bad_testEntries he

/-- **Generic inputs have no unique output.** Over a field of characteristic zero and for
generic input, every output of the original local equation has a second, different output. -/
theorem generically_second_output [CharZero K] :
    Generically fun x : Fin 3 × Fin 3 → K ↦
      ∀ q' : Triple (Label K), LocalEquation block (coordTriple x) q' →
        ∃ q'' : Triple (Label K), LocalEquation block (coordTriple x) q'' ∧ q'' ≠ q' :=
  ⟨badPoly, badPoly_ne_zero, fun x hx q' h ↦
    ⟨tau q', second_output _ q' (by rwa [eval_badPoly] at hx) h⟩⟩

/-- **Generic outputs have no unique input.** Over a field of characteristic zero and for
generic output, every input of the original local equation has a second, different input. -/
theorem generically_second_input [CharZero K] :
    Generically fun x : Fin 3 × Fin 3 → K ↦
      ∀ q : Triple (Label K), LocalEquation block q (coordTriple x) →
        ∃ q₂ : Triple (Label K), LocalEquation block q₂ (coordTriple x) ∧ q₂ ≠ q :=
  ⟨invBadPoly, invBadPoly_ne_zero, fun x hx q h ↦
    ⟨swapTriple (tau (swapTriple q)), second_input q _ (by rwa [eval_invBadPoly] at hx) h⟩⟩

/-- A relation that generically has a second solution for every solution is not generically
the graph of a map. -/
theorem not_generically_unique_of_second {σ Y : Type*} [Infinite K]
    {P : (σ → K) → Y → Prop}
    (h2 : Generically fun x ↦ ∀ y, P x y → ∃ y', P x y' ∧ y' ≠ y) (f : (σ → K) → Y) :
    ¬ Generically fun x ↦ ∀ y, P x y ↔ y = f x := by
  intro h
  obtain ⟨x, h1, hx⟩ := (h.and h2).exists_point
  obtain ⟨y', hy', hne⟩ := hx (f x) ((h1 (f x)).mpr rfl)
  exact hne ((h1 y').mp hy')

/-- **No local map.** Over a field of characteristic zero, no map `R` gives the unique output
of the original local equation at a generic input. -/
theorem not_generically_unique_output [CharZero K] (R : Triple (Label K) → Triple (Label K)) :
    ¬ Generically fun x : Fin 3 × Fin 3 → K ↦
      ∀ q' : Triple (Label K), LocalEquation block (coordTriple x) q' ↔ q' = R (coordTriple x) :=
  not_generically_unique_of_second generically_second_output fun x ↦ R (coordTriple x)

/-- **No inverse local map.** Over a field of characteristic zero, no map `R'` gives the unique
input of the original local equation at a generic output. -/
theorem not_generically_unique_input [CharZero K] (R' : Triple (Label K) → Triple (Label K)) :
    ¬ Generically fun x : Fin 3 × Fin 3 → K ↦
      ∀ q : Triple (Label K), LocalEquation block q (coordTriple x) ↔ q = R' (coordTriple x) :=
  not_generically_unique_of_second generically_second_input fun x ↦ R' (coordTriple x)

/-! ### The polynomial family -/

variable (K) in
/-- The polynomial family `[[b + c + 1, b], [c, d]]` in the coordinates `b = X 0`, `c = X 1`,
`d = X 2`. -/
noncomputable def polyBlock : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3) K) :=
  !![X 0 + X 1 + 1, X 0; X 1, X 2]

theorem polyBlock_det_ne_zero : (polyBlock K).det ≠ 0 := by
  intro h
  have he := congrArg (eval (![0, 0, 1] : Fin 3 → K)) h
  simp [polyBlock, Matrix.det_fin_two] at he

/-- The polynomial family evaluates to `block`. -/
theorem evalBlock_polyBlock (v : Fin 3 → K) :
    evalBlock (polyBlock K) v = block (tripleEquiv K v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [evalBlock, polyBlock, block]

theorem localEquation_poly_iff (q q' : Triple (Fin 3 → K)) :
    LocalEquation (evalBlock (polyBlock K)) q q' ↔
      LocalEquation block (mapTriple (tripleEquiv K) q) (mapTriple (tripleEquiv K) q') := by
  simp only [LocalEquation, evalBlock_polyBlock, mapTriple]

omit [Field K] in
theorem mapTriple_symm (p : Triple (Label K)) :
    mapTriple (tripleEquiv K) (mapTriple (tripleEquiv K).symm p) = p := by
  simp only [mapTriple, Equiv.apply_symm_apply]

/-- Generic inputs of the polynomial family have no unique output. -/
theorem generically_second_output_poly [CharZero K] :
    Generically fun x : Fin 3 × Fin 3 → K ↦
      ∀ q' : Triple (Fin 3 → K), LocalEquation (evalBlock (polyBlock K)) (tripleOf x) q' →
        ∃ q'' : Triple (Fin 3 → K),
          LocalEquation (evalBlock (polyBlock K)) (tripleOf x) q'' ∧ q'' ≠ q' :=
  generically_second_output.mono fun x hx q' h ↦ by
    rw [localEquation_poly_iff] at h
    obtain ⟨p, hp, hne⟩ := hx _ h
    refine ⟨mapTriple (tripleEquiv K).symm p, ?_, fun he ↦ hne ?_⟩
    · rw [localEquation_poly_iff, mapTriple_symm]
      exact hp
    · rw [← he, mapTriple_symm]

/-- Generic outputs of the polynomial family have no unique input. -/
theorem generically_second_input_poly [CharZero K] :
    Generically fun x : Fin 3 × Fin 3 → K ↦
      ∀ q : Triple (Fin 3 → K), LocalEquation (evalBlock (polyBlock K)) q (tripleOf x) →
        ∃ q₂ : Triple (Fin 3 → K),
          LocalEquation (evalBlock (polyBlock K)) q₂ (tripleOf x) ∧ q₂ ≠ q :=
  generically_second_input.mono fun x hx q h ↦ by
    rw [localEquation_poly_iff] at h
    obtain ⟨p, hp, hne⟩ := hx _ h
    refine ⟨mapTriple (tripleEquiv K).symm p, ?_, fun he ↦ hne ?_⟩
    · rw [localEquation_poly_iff, mapTriple_symm]
      exact hp
    · rw [← he, mapTriple_symm]

/-- No map gives the unique output of the polynomial family at a generic input: the first
hypothesis of `TGL2Birational.BirationalClaim K 3` fails. -/
theorem not_generically_unique_output_poly [CharZero K]
    (R : Triple (Fin 3 → K) → Triple (Fin 3 → K)) :
    ¬ Generically fun x : Fin 3 × Fin 3 → K ↦
      ∀ q' : Triple (Fin 3 → K),
        LocalEquation (evalBlock (polyBlock K)) (tripleOf x) q' ↔ q' = R (tripleOf x) :=
  not_generically_unique_of_second generically_second_output_poly fun x ↦ R (tripleOf x)

/-- No map gives the unique input of the polynomial family at a generic output: the second
hypothesis of `TGL2Birational.BirationalClaim K 3` fails. -/
theorem not_generically_unique_input_poly [CharZero K]
    (R' : Triple (Fin 3 → K) → Triple (Fin 3 → K)) :
    ¬ Generically fun x : Fin 3 × Fin 3 → K ↦
      ∀ q : Triple (Fin 3 → K),
        LocalEquation (evalBlock (polyBlock K)) q (tripleOf x) ↔ q = R' (tripleOf x) :=
  not_generically_unique_of_second generically_second_input_poly fun x ↦ R' (tripleOf x)

/-- **The affine hyperplane family is not birational.** Over a field of characteristic zero the
polynomial family `[[b + c + 1, b], [c, d]]` on `𝔸³` has nonzero determinant, and there are no
maps `R`, `R'` that give the unique output at a generic input and the unique input at a generic
output. So the hypotheses of `TGL2Birational.BirationalClaim K 3` do not hold for this family.
Each of the two hypotheses fails separately (`not_generically_unique_output_poly`,
`not_generically_unique_input_poly`). -/
theorem not_birational [CharZero K] :
    (polyBlock K).det ≠ 0 ∧
    ¬ ∃ R R' : Triple (Fin 3 → K) → Triple (Fin 3 → K),
      (Generically fun x : Fin 3 × Fin 3 → K ↦
        ∀ q' : Triple (Fin 3 → K),
          LocalEquation (evalBlock (polyBlock K)) (tripleOf x) q' ↔ q' = R (tripleOf x)) ∧
      (Generically fun x : Fin 3 × Fin 3 → K ↦
        ∀ q : Triple (Fin 3 → K),
          LocalEquation (evalBlock (polyBlock K)) q (tripleOf x) ↔ q = R' (tripleOf x)) :=
  ⟨polyBlock_det_ne_zero, fun ⟨R, _, hR, _⟩ ↦ not_generically_unique_output_poly R hR⟩

end IntegrableSystems.Simplex.QuickOpen.HyperplaneAffine
