module

public import IntegrableSystems.Simplex.TGL2Birational.Claim

/-!
# The linear hyperplanes `a = β b + γ c` of `GL₂`: a birational local map

The label variety is `X = K³` with coordinates `(b, c, d)`. For parameters `β, γ ∈ K` the shared
block is

    A_{β,γ}(b, c, d) = [[β b + γ c, b], [c, d]],

the hyperplane `a = β b + γ c` of `2 × 2` matrices. The case `β = γ = 1` is
`TGL2Birational/Family.lean`; this file follows it with the two parameters.

For `β ≠ 0` and `γ ≠ 0` the original local equation

    A₁₂(u) A₁₃(v) A₂₃(w) = A₂₃(z) A₁₃(y) A₁₂(x)          (q = (x, y, z), q' = (u, v, w))

has, for generic input, exactly one output, the explicit rational map `localMap β γ`. The
family is closed under transposition with the parameters exchanged,
`A_{γ,β}(c, b, d) = A_{β,γ}(b, c, d)ᵀ`, and transposing the local equation exchanges its two
sides. So for generic output there is exactly one input, `invMap β γ`. The local map is
birational.

Main results, for every field `K` and all `β ≠ 0`, `γ ≠ 0`:

* `localEquation_iff`: the local equation says `forward β γ q' = reverse β γ q` (nine entries);
  this needs no hypothesis on `β, γ`.
* `forward_solve`, `solve_forward`: on the principal open set `guard β γ ≠ 0`, `forward β γ` and
  `solve β γ` are inverse to each other.
* `local_iff`: for every input in `Domain β γ`, a candidate output in `X³` solves the local
  equation if and only if it equals `localMap β γ` of the input.
* `inverse_local_iff`: for every output in `InvDomain β γ`, a candidate input in `X³` solves the
  local equation if and only if it equals `invMap β γ` of the output.
* `localMap_eq_of_forward`: a certificate for one value of the local map.
* `generically_local_iff`, `generically_inverse_local_iff`: the two uniqueness statements for
  generic input and generic output in `K⁹`, with all blocks invertible.
* `generically_poly_local_iff`, `generically_poly_inverse_local_iff`: the same for the polynomial
  family `polyBlock β γ` on `𝔸³`, in the form of `TGL2Birational.BirationalClaim`.
* `rationalLocal`: the local map preserves rational dependence of labels on its domain.

The tetrahedron equation is treated in `HyperplaneWitness.lean`. The formula for `solve` was
found and checked symbolically by `scripts/cas/quick_open/hyp_map.py` (discovery data only).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.QuickOpen.Hyperplane

open Matrix MvPolynomial
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic (Generically NearAt RationalAt RationalLocal evalBlock
  tripleOf stateOf mapTriple conjMap eq_conjMap_iff paths_conjMap_iff tripleEquiv
  tripleEquiv_apply)
open IntegrableSystems.Simplex.TGL2Birational hiding forward reverse reverse_eq_tr blockDet
  det_forward det_reverse block block_det block_swap solve localMap invMap Domain InvDomain
  localEquation_iff forward_solve solve_forward localMap_spec local_iff inverse_local_iff
  invMap_spec invMap_localMap localMap_invMap det_ne_zero_of_domain localMap_det_ne_zero
  det_ne_zero_of_invDomain invMap_det_ne_zero rationalEntriesAt_reverse rationalAt_solve
  rationalLocal ratState_coordState guardPoly invGuardPoly eval_guardPoly eval_invGuardPoly
  testPoint guardPoly_ne_zero invGuardPoly_ne_zero generically_local_iff
  generically_inverse_local_iff polyBlock polyBlock_det_ne_zero evalBlock_polyBlock polyMap
  polyInvMap counterexample not_birationalClaim_three

section Polynomial

variable {R : Type*} [CommRing R]

/-- The entry polynomial `S = m₁₁ - γ m₂₁`. -/
def entryS (γ : R) (M : Entries R) : R := M.m11 - γ * M.m21

/-- The entry polynomial `G`: the `2 × 2` determinant of rows `1, 2` of the columns `e₁` and
`e₂ - β e₃`. -/
def entryG (β : R) (M : Entries R) : R :=
  M.m11 * (M.m22 - β * M.m23) - M.m21 * (M.m12 - β * M.m13)

/-- The entry polynomial `Q = m₃₁ N G - m₃₂ S P`, the common denominator of the first output
block. -/
def entryQ (β γ : R) (M : Entries R) : R :=
  M.m31 * M.N * entryG β M - M.m32 * entryS γ M * M.P

/-- The polynomial whose nonvanishing defines the domain of `solve β γ`. The last factor is the
determinant. -/
def guard (β γ : R) (M : Entries R) : R :=
  M.m32 * entryS γ M * M.N * entryG β M * entryQ β γ M * M.E * M.det

/-- The entries of `A₁₂(u) A₁₃(v) A₂₃(w)` for the block `[[β b + γ c, b], [c, d]]`. -/
def forward (β γ : R) : Triple (Label R) → Entries R
  | ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3)) =>
    { m11 := (β * b1 + γ * c1) * (β * b2 + γ * c2)
      m12 := b1 * (β * b3 + γ * c3) + (β * b1 + γ * c1) * b2 * c3
      m13 := b1 * b3 + (β * b1 + γ * c1) * b2 * d3
      m21 := c1 * (β * b2 + γ * c2)
      m22 := d1 * (β * b3 + γ * c3) + c1 * b2 * c3
      m23 := d1 * b3 + c1 * b2 * d3
      m31 := c2
      m32 := d2 * c3
      m33 := d2 * d3 }

/-- The entries of `A₂₃(z) A₁₃(y) A₁₂(x)` for the block `[[β b + γ c, b], [c, d]]`. -/
def reverse (β γ : R) : Triple (Label R) → Entries R
  | ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3)) =>
    { m11 := (β * b2 + γ * c2) * (β * b1 + γ * c1)
      m12 := (β * b2 + γ * c2) * b1
      m13 := b2
      m21 := b3 * c2 * (β * b1 + γ * c1) + (β * b3 + γ * c3) * c1
      m22 := b3 * c2 * b1 + (β * b3 + γ * c3) * d1
      m23 := b3 * d2
      m31 := d3 * c2 * (β * b1 + γ * c1) + c3 * c1
      m32 := d3 * c2 * b1 + c3 * d1
      m33 := d3 * d2 }

/-- Transposition exchanges the two sides of the local equation and the two parameters. -/
theorem reverse_eq_tr (β γ : R) (q : Triple (Label R)) :
    reverse β γ q = (forward γ β (swapTriple q)).tr := by
  obtain ⟨⟨b1, c1, d1⟩, ⟨b2, c2, d2⟩, ⟨b3, c3, d3⟩⟩ := q
  ext <;> simp only [reverse, forward, swapTriple, swap, Entries.tr] <;> ring

/-- The determinant of a block, as a polynomial in its label. -/
def blockDet (β γ : R) (l : Label R) : R := (β * l.1 + γ * l.2.1) * l.2.2 - l.1 * l.2.1

theorem det_forward (β γ : R) (u v w : Label R) :
    (forward β γ (u, v, w)).det = blockDet β γ u * blockDet β γ v * blockDet β γ w := by
  obtain ⟨b1, c1, d1⟩ := u
  obtain ⟨b2, c2, d2⟩ := v
  obtain ⟨b3, c3, d3⟩ := w
  simp only [forward, Entries.det, blockDet]
  ring

theorem det_reverse (β γ : R) (x y z : Label R) :
    (reverse β γ (x, y, z)).det = blockDet β γ x * blockDet β γ y * blockDet β γ z := by
  obtain ⟨b1, c1, d1⟩ := x
  obtain ⟨b2, c2, d2⟩ := y
  obtain ⟨b3, c3, d3⟩ := z
  simp only [reverse, Entries.det, blockDet]
  ring

section Factor

/-! The entry polynomials of a forward product factor through the labels. -/

variable (β γ b1 c1 d1 b2 c2 d2 b3 c3 d3 : R)

theorem N_forward :
    (forward β γ ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3))).N =
      b1 * d2 * blockDet β γ (b3, c3, d3) := by
  simp only [forward, Entries.N, blockDet]
  ring

theorem Δ_forward :
    (forward β γ ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3))).Δ =
      d1 * d2 * blockDet β γ (b3, c3, d3) := by
  simp only [forward, Entries.Δ, blockDet]
  ring

theorem E_forward :
    (forward β γ ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3))).E =
      (β * b2 + γ * c2) * d2 * blockDet β γ (b1, c1, d1) * blockDet β γ (b3, c3, d3) := by
  simp only [forward, Entries.E, Entries.Δ, Entries.N, blockDet]
  ring

theorem entryS_forward :
    entryS γ (forward β γ ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3))) =
      β * b1 * (β * b2 + γ * c2) := by
  simp only [forward, entryS]
  ring

theorem entryG_forward :
    entryG β (forward β γ ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3))) =
      γ * c3 * (β * b2 + γ * c2) * blockDet β γ (b1, c1, d1) := by
  simp only [forward, entryG, blockDet]
  ring

theorem P_forward :
    (forward β γ ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3))).P =
      -(b2 * blockDet β γ (b1, c1, d1) * blockDet β γ (b3, c3, d3)) := by
  simp only [forward, Entries.P, blockDet]
  ring

theorem T_forward :
    (forward β γ ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3))).T =
      b3 * (β * b2 + γ * c2) * blockDet β γ (b1, c1, d1) := by
  simp only [forward, Entries.T, blockDet]
  ring

theorem entryQ_forward :
    entryQ β γ (forward β γ ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3))) =
      b1 * c3 * d2 * (β * b2 + γ * c2) ^ 2 * blockDet β γ (b1, c1, d1) *
        blockDet β γ (b3, c3, d3) := by
  rw [entryQ, N_forward, entryG_forward, entryS_forward, P_forward]
  simp only [forward]
  ring

/-- The guard of a forward product is a product of label coordinates, of `β`, `γ`, of the
upper-left entry of the middle block and of the three block determinants. -/
theorem guard_forward :
    guard β γ (forward β γ ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3))) =
      d2 * c3 * (β * b1 * (β * b2 + γ * c2)) * (b1 * d2 * blockDet β γ (b3, c3, d3)) *
        (γ * c3 * (β * b2 + γ * c2) * blockDet β γ (b1, c1, d1)) *
        (b1 * c3 * d2 * (β * b2 + γ * c2) ^ 2 * blockDet β γ (b1, c1, d1) *
          blockDet β γ (b3, c3, d3)) *
        ((β * b2 + γ * c2) * d2 * blockDet β γ (b1, c1, d1) * blockDet β γ (b3, c3, d3)) *
        (blockDet β γ (b1, c1, d1) * blockDet β γ (b2, c2, d2) * blockDet β γ (b3, c3, d3)) := by
  rw [guard, entryS_forward, N_forward, entryG_forward, entryQ_forward, E_forward, det_forward]
  rfl

end Factor

end Polynomial

variable {K : Type*} [Field K]

/-- The block `[[β b + γ c, b], [c, d]]`. -/
def block (β γ : K) (l : Label K) : Matrix (Fin 2) (Fin 2) K :=
  !![β * l.1 + γ * l.2.1, l.1; l.2.1, l.2.2]

theorem block_det (β γ : K) (l : Label K) : (block β γ l).det = blockDet β γ l := by
  simp [block, Matrix.det_fin_two, blockDet]

/-- The family is closed under transposition, with the two parameters exchanged. -/
theorem block_swap (β γ : K) (l : Label K) : block γ β (swap l) = (block β γ l)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block, swap, add_comm]

/-- The explicit rational inverse of `forward β γ`. -/
def solve (β γ : K) (M : Entries K) : Triple (Label K) :=
  ((entryS γ M * M.N * entryG β M / (β * γ * entryQ β γ M),
      M.m21 * M.N * entryG β M / (γ * entryQ β γ M),
      entryS γ M * M.Δ * entryG β M / (β * γ * entryQ β γ M)),
    (-(γ * M.m32 * entryS γ M * M.P) / (β * (M.N * entryG β M)), M.m31,
      M.m32 * entryS γ M * M.E / (β * entryQ β γ M)),
    (β * γ * M.T * entryQ β γ M / (entryS γ M * entryG β M * M.E),
      β * entryQ β γ M / (entryS γ M * M.E),
      β * M.m33 * entryQ β γ M / (M.m32 * entryS γ M * M.E)))

/-- The explicit rational local map: the output for input `q`. -/
def localMap (β γ : K) (q : Triple (Label K)) : Triple (Label K) := solve β γ (reverse β γ q)

/-- The explicit rational inverse local map: the input for output `q'`. -/
def invMap (β γ : K) (q' : Triple (Label K)) : Triple (Label K) :=
  swapTriple (solve γ β (forward β γ q').tr)

/-- The domain of the local map: a principal open subset of `X³ = K⁹`. -/
def Domain (β γ : K) (q : Triple (Label K)) : Prop := guard β γ (reverse β γ q) ≠ 0

/-- The domain of the inverse local map: a principal open subset of `X³ = K⁹`. -/
def InvDomain (β γ : K) (q' : Triple (Label K)) : Prop := guard γ β (forward β γ q').tr ≠ 0

private theorem forward_product (β γ b1 c1 d1 b2 c2 d2 b3 c3 d3 : K) :
    emb12 (block β γ (b1, c1, d1)) * emb13 (block β γ (b2, c2, d2)) *
        emb23 (block β γ (b3, c3, d3)) =
      !![(β * b1 + γ * c1) * (β * b2 + γ * c2),
          b1 * (β * b3 + γ * c3) + (β * b1 + γ * c1) * b2 * c3,
          b1 * b3 + (β * b1 + γ * c1) * b2 * d3;
        c1 * (β * b2 + γ * c2), d1 * (β * b3 + γ * c3) + c1 * b2 * c3,
          d1 * b3 + c1 * b2 * d3;
        c2, d2 * c3, d2 * d3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem reverse_product (β γ b1 c1 d1 b2 c2 d2 b3 c3 d3 : K) :
    emb23 (block β γ (b3, c3, d3)) * emb13 (block β γ (b2, c2, d2)) *
        emb12 (block β γ (b1, c1, d1)) =
      !![(β * b2 + γ * c2) * (β * b1 + γ * c1), (β * b2 + γ * c2) * b1, b2;
        b3 * c2 * (β * b1 + γ * c1) + (β * b3 + γ * c3) * c1,
          b3 * c2 * b1 + (β * b3 + γ * c3) * d1, b3 * d2;
        d3 * c2 * (β * b1 + γ * c1) + c3 * c1, d3 * c2 * b1 + c3 * d1, d3 * d2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The original local equation says that the two triple products have the same nine
entries. -/
theorem localEquation_iff (β γ : K) (q q' : Triple (Label K)) :
    LocalEquation (block β γ) q q' ↔ forward β γ q' = reverse β γ q := by
  obtain ⟨⟨b1, c1, d1⟩, ⟨b2, c2, d2⟩, ⟨b3, c3, d3⟩⟩ := q
  obtain ⟨⟨e1, f1, g1⟩, ⟨e2, f2, g2⟩, ⟨e3, f3, g3⟩⟩ := q'
  rw [LocalEquation, forward_product, reverse_product]
  simp only [forward, reverse, Entries.mk.injEq]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using congrArg (fun M ↦ M 0 0) h
    · simpa using congrArg (fun M ↦ M 0 1) h
    · simpa using congrArg (fun M ↦ M 0 2) h
    · simpa using congrArg (fun M ↦ M 1 0) h
    · simpa using congrArg (fun M ↦ M 1 1) h
    · simpa using congrArg (fun M ↦ M 1 2) h
    · simpa using congrArg (fun M ↦ M 2 0) h
    · simpa using congrArg (fun M ↦ M 2 1) h
    · simpa using congrArg (fun M ↦ M 2 2) h
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- On the principal open set of the guard, `solve β γ` is a right inverse of `forward β γ`. -/
theorem forward_solve (β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0) {M : Entries K}
    (hM : guard β γ M ≠ 0) : forward β γ (solve β γ M) = M := by
  simp only [guard, mul_ne_zero_iff] at hM
  obtain ⟨⟨⟨⟨⟨⟨h32, hS⟩, hN⟩, hG⟩, hQ⟩, hE⟩, -⟩ := hM
  have hQd : entryQ β γ M = M.m31 * M.N * entryG β M - M.m32 * entryS γ M * M.P := rfl
  have hk : β * (-(γ * M.m32 * entryS γ M * M.P) / (β * (M.N * entryG β M))) + γ * M.m31 =
      γ * entryQ β γ M / (M.N * entryG β M) := by
    rw [hQd]
    field_simp
    ring
  have hu : β * (entryS γ M * M.N * entryG β M / (β * γ * entryQ β γ M)) +
      γ * (M.m21 * M.N * entryG β M / (γ * entryQ β γ M)) =
      M.m11 * M.N * entryG β M / (γ * entryQ β γ M) := by
    simp only [entryS]
    field_simp
    ring
  ext
  · simp only [solve, forward]
    rw [hu, hk]
    field_simp
  · simp only [solve, forward]
    rw [hu]
    field_simp
    simp only [Entries.N, entryG, Entries.P, Entries.T, Entries.E, Entries.Δ]
    ring
  · simp only [solve, forward]
    rw [hu]
    field_simp
    simp only [Entries.N, Entries.P, Entries.T, Entries.E, Entries.Δ]
    ring
  · simp only [solve, forward]
    rw [hk]
    field_simp
  · simp only [solve, forward]
    field_simp
    simp only [Entries.N, entryG, Entries.P, Entries.T, Entries.E, Entries.Δ]
    ring
  · simp only [solve, forward]
    field_simp
    simp only [Entries.N, Entries.P, Entries.T, Entries.E, Entries.Δ]
    ring
  · simp only [solve, forward]
  · simp only [solve, forward]
    field_simp
  · simp only [solve, forward]
    field_simp

/-- On the principal open set of the guard, `solve β γ` is a left inverse of `forward β γ`.
The triple `q'` is arbitrary: no invertibility of its blocks is assumed. -/
theorem solve_forward (β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0) (q' : Triple (Label K))
    (h : guard β γ (forward β γ q') ≠ 0) : solve β γ (forward β γ q') = q' := by
  obtain ⟨⟨b1, c1, d1⟩, ⟨b2, c2, d2⟩, ⟨b3, c3, d3⟩⟩ := q'
  have eN := N_forward β γ b1 c1 d1 b2 c2 d2 b3 c3 d3
  have eΔ := Δ_forward β γ b1 c1 d1 b2 c2 d2 b3 c3 d3
  have eE := E_forward β γ b1 c1 d1 b2 c2 d2 b3 c3 d3
  have eS := entryS_forward β γ b1 c1 d1 b2 c2 d2 b3 c3 d3
  have eG := entryG_forward β γ b1 c1 d1 b2 c2 d2 b3 c3 d3
  have eP := P_forward β γ b1 c1 d1 b2 c2 d2 b3 c3 d3
  have eT := T_forward β γ b1 c1 d1 b2 c2 d2 b3 c3 d3
  have eQ := entryQ_forward β γ b1 c1 d1 b2 c2 d2 b3 c3 d3
  have e21 : (forward β γ ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3))).m21 =
      c1 * (β * b2 + γ * c2) := rfl
  have e31 : (forward β γ ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3))).m31 = c2 := rfl
  have e32 : (forward β γ ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3))).m32 = d2 * c3 := rfl
  have e33 : (forward β γ ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3))).m33 = d2 * d3 := rfl
  generalize forward β γ ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3)) = M
    at h eN eΔ eE eS eG eP eT eQ e21 e31 e32 e33 ⊢
  generalize blockDet β γ (b1, c1, d1) = δ1 at eE eG eP eT eQ
  generalize blockDet β γ (b3, c3, d3) = δ3 at eN eΔ eE eP eQ
  simp only [guard, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨h32, hS⟩, hN⟩, hG⟩, hQ⟩, hE⟩, -⟩ := h
  simp only [solve, Prod.mk.injEq]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, e31, ?_⟩, ?_, ?_, ?_⟩
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero hβ hγ) hQ)).mpr ?_
    rw [eS, eN, eG, eQ]
    ring
  · refine (div_eq_iff (mul_ne_zero hγ hQ)).mpr ?_
    rw [e21, eN, eG, eQ]
    ring
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero hβ hγ) hQ)).mpr ?_
    rw [eS, eΔ, eG, eQ]
    ring
  · refine (div_eq_iff (mul_ne_zero hβ (mul_ne_zero hN hG))).mpr ?_
    rw [e32, eS, eP, eN, eG]
    ring
  · refine (div_eq_iff (mul_ne_zero hβ hQ)).mpr ?_
    rw [e32, eS, eE, eQ]
    ring
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero hS hG) hE)).mpr ?_
    rw [eT, eQ, eS, eG, eE]
    ring
  · refine (div_eq_iff (mul_ne_zero hS hE)).mpr ?_
    rw [eQ, eS, eE]
    ring
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero h32 hS) hE)).mpr ?_
    rw [e33, eQ, e32, eS, eE]
    ring

/-- On its domain the explicit map solves the original local equation. -/
theorem localMap_spec (β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0) (q : Triple (Label K))
    (hq : Domain β γ q) : LocalEquation (block β γ) q (localMap β γ q) :=
  (localEquation_iff β γ q _).mpr (forward_solve β γ hβ hγ hq)

/-- Generic local uniqueness of the output, pointwise form: for every input in the domain,
the original local equation holds exactly for the explicit output, among all candidate
outputs in `X³`. -/
theorem local_iff (β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0) (q : Triple (Label K))
    (hq : Domain β γ q) (q' : Triple (Label K)) :
    LocalEquation (block β γ) q q' ↔ q' = localMap β γ q := by
  rw [localEquation_iff]
  constructor
  · intro h
    rw [localMap, ← h]
    exact (solve_forward β γ hβ hγ q' (h ▸ hq)).symm
  · rintro rfl
    exact forward_solve β γ hβ hγ hq

/-- Generic local uniqueness of the input, pointwise form: for every output in the inverse
domain, the original local equation holds exactly for the explicit input, among all candidate
inputs in `X³`. -/
theorem inverse_local_iff (β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0) (q' : Triple (Label K))
    (hq' : InvDomain β γ q') (q : Triple (Label K)) :
    LocalEquation (block β γ) q q' ↔ q = invMap β γ q' := by
  rw [localEquation_iff, reverse_eq_tr]
  constructor
  · intro h
    have h' : (forward β γ q').tr = forward γ β (swapTriple q) := by rw [h, Entries.tr_tr]
    rw [invMap, h', solve_forward γ β hγ hβ _ (h' ▸ hq'), swapTriple_swapTriple]
  · rintro rfl
    rw [invMap, swapTriple_swapTriple, forward_solve γ β hγ hβ hq', Entries.tr_tr]

/-- The explicit input solves the original local equation for every output in the inverse
domain. -/
theorem invMap_spec (β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0) (q' : Triple (Label K))
    (hq' : InvDomain β γ q') : LocalEquation (block β γ) (invMap β γ q') q' :=
  (inverse_local_iff β γ hβ hγ q' hq' _).mpr rfl

/-- The two explicit maps are inverse to each other on their domains. -/
theorem invMap_localMap (β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0) (q : Triple (Label K))
    (hq : Domain β γ q) (hq' : InvDomain β γ (localMap β γ q)) :
    invMap β γ (localMap β γ q) = q :=
  ((inverse_local_iff β γ hβ hγ _ hq' q).mp (localMap_spec β γ hβ hγ q hq)).symm

theorem localMap_invMap (β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0) (q' : Triple (Label K))
    (hq' : InvDomain β γ q') (hq : Domain β γ (invMap β γ q')) :
    localMap β γ (invMap β γ q') = q' :=
  ((local_iff β γ hβ hγ _ hq q').mp (invMap_spec β γ hβ hγ q' hq')).symm

/-- A certificate for one value of the local map: a triple `q'` whose forward product is the
reverse product of `q`, with `b₁, c₃, d₂ ≠ 0`, nonzero upper-left entry of the middle block and
three invertible blocks, is the value of the local map at `q`, and `q` lies in the domain. -/
theorem localMap_eq_of_forward (β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0) {q : Triple (Label K)}
    {b1 c1 d1 b2 c2 d2 b3 c3 d3 : K}
    (h : forward β γ ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3)) = reverse β γ q)
    (hb1 : b1 ≠ 0) (hc3 : c3 ≠ 0) (hd2 : d2 ≠ 0) (ha2 : β * b2 + γ * c2 ≠ 0)
    (hδ1 : blockDet β γ (b1, c1, d1) ≠ 0) (hδ2 : blockDet β γ (b2, c2, d2) ≠ 0)
    (hδ3 : blockDet β γ (b3, c3, d3) ≠ 0) :
    Domain β γ q ∧ localMap β γ q = ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3)) := by
  have hg : guard β γ (forward β γ ((b1, c1, d1), (b2, c2, d2), (b3, c3, d3))) ≠ 0 := by
    rw [guard_forward]
    repeat' first | assumption | apply mul_ne_zero | apply pow_ne_zero
  refine ⟨?_, ?_⟩
  · rw [Domain, ← h]
    exact hg
  · rw [localMap, ← h]
    exact solve_forward β γ hβ hγ _ hg

/-- All three input blocks are invertible on the domain. -/
theorem det_ne_zero_of_domain (β γ : K) (q : Triple (Label K)) (hq : Domain β γ q) :
    (block β γ q.1).det ≠ 0 ∧ (block β γ q.2.1).det ≠ 0 ∧ (block β γ q.2.2).det ≠ 0 := by
  obtain ⟨x, y, z⟩ := q
  have h := right_ne_zero_of_mul hq
  rw [det_reverse] at h
  simp only [block_det]
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h),
    right_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

/-- All three output blocks are invertible on the domain. -/
theorem localMap_det_ne_zero (β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0) (q : Triple (Label K))
    (hq : Domain β γ q) :
    (block β γ (localMap β γ q).1).det ≠ 0 ∧ (block β γ (localMap β γ q).2.1).det ≠ 0 ∧
      (block β γ (localMap β γ q).2.2).det ≠ 0 := by
  have h := right_ne_zero_of_mul hq
  have hf : forward β γ (localMap β γ q) = reverse β γ q := forward_solve β γ hβ hγ hq
  rw [← hf] at h
  generalize localMap β γ q = t at h ⊢
  obtain ⟨u, v, w⟩ := t
  rw [det_forward] at h
  simp only [block_det]
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h),
    right_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

/-- All three output blocks are invertible on the inverse domain. -/
theorem det_ne_zero_of_invDomain (β γ : K) (q' : Triple (Label K)) (hq' : InvDomain β γ q') :
    (block β γ q'.1).det ≠ 0 ∧ (block β γ q'.2.1).det ≠ 0 ∧ (block β γ q'.2.2).det ≠ 0 := by
  obtain ⟨u, v, w⟩ := q'
  have h := right_ne_zero_of_mul hq'
  rw [Entries.det_tr, det_forward] at h
  simp only [block_det]
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h),
    right_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

/-- All three input blocks are invertible on the inverse domain. -/
theorem invMap_det_ne_zero (β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0) (q' : Triple (Label K))
    (hq' : InvDomain β γ q') :
    (block β γ (invMap β γ q').1).det ≠ 0 ∧ (block β γ (invMap β γ q').2.1).det ≠ 0 ∧
      (block β γ (invMap β γ q').2.2).det ≠ 0 := by
  have h := right_ne_zero_of_mul hq'
  have hf : reverse β γ (invMap β γ q') = forward β γ q' := by
    rw [reverse_eq_tr, invMap, swapTriple_swapTriple, forward_solve γ β hγ hβ hq',
      Entries.tr_tr]
  rw [Entries.det_tr, ← hf] at h
  generalize invMap β γ q' = t at h ⊢
  obtain ⟨x, y, z⟩ := t
  rw [det_reverse] at h
  simp only [block_det]
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h),
    right_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

/-! ### Rational dependence -/

section Rational

variable {σ : Type*}

/-- The entries of the reversed product are polynomial in the nine input coordinates. -/
theorem rationalEntriesAt_reverse (β γ : K) {p : σ → K}
    {b1 c1 d1 b2 c2 d2 b3 c3 d3 : (σ → K) → K}
    (hb1 : RationalAt p b1) (hc1 : RationalAt p c1) (hd1 : RationalAt p d1)
    (hb2 : RationalAt p b2) (hc2 : RationalAt p c2) (hd2 : RationalAt p d2)
    (hb3 : RationalAt p b3) (hc3 : RationalAt p c3) (hd3 : RationalAt p d3) :
    RationalEntriesAt p fun x ↦
      reverse β γ ((b1 x, c1 x, d1 x), (b2 x, c2 x, d2 x), (b3 x, c3 x, d3 x)) := by
  simp only [RationalEntriesAt, reverse]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> rational_at

/-- The guard and the nine outputs of `solve β γ` depend rationally on `x` near `p` when the
nine entries do and the guard does not vanish at `p`. -/
theorem rationalAt_solve (β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0) {p : σ → K}
    {M : (σ → K) → Entries K} (hM : RationalEntriesAt p M) :
    RationalAt p (fun x ↦ guard β γ (M x)) ∧
    (guard β γ (M p) ≠ 0 →
      (RationalAt p (fun x ↦ (solve β γ (M x)).1.1) ∧
        RationalAt p (fun x ↦ (solve β γ (M x)).1.2.1) ∧
        RationalAt p (fun x ↦ (solve β γ (M x)).1.2.2)) ∧
      (RationalAt p (fun x ↦ (solve β γ (M x)).2.1.1) ∧
        RationalAt p (fun x ↦ (solve β γ (M x)).2.1.2.1) ∧
        RationalAt p (fun x ↦ (solve β γ (M x)).2.1.2.2)) ∧
      (RationalAt p (fun x ↦ (solve β γ (M x)).2.2.1) ∧
        RationalAt p (fun x ↦ (solve β γ (M x)).2.2.2.1) ∧
        RationalAt p (fun x ↦ (solve β γ (M x)).2.2.2.2))) := by
  obtain ⟨⟨h11, h12, h13⟩, ⟨h21, h22, h23⟩, h31, h32, h33⟩ := hM
  have cβ : RationalAt p fun _ ↦ β := RationalAt.const p β
  have cγ : RationalAt p fun _ ↦ γ := RationalAt.const p γ
  have hN : RationalAt p fun x ↦ (M x).N := by
    simp only [Entries.N]
    rational_at
  have hΔ : RationalAt p fun x ↦ (M x).Δ := by
    simp only [Entries.Δ]
    rational_at
  have hE : RationalAt p fun x ↦ (M x).E := by
    simp only [Entries.E, Entries.Δ, Entries.N]
    rational_at
  have hG : RationalAt p fun x ↦ entryG β (M x) := by
    simp only [entryG]
    rational_at
  have hP : RationalAt p fun x ↦ (M x).P := by
    simp only [Entries.P]
    rational_at
  have hS : RationalAt p fun x ↦ entryS γ (M x) := by
    simp only [entryS]
    rational_at
  have hT : RationalAt p fun x ↦ (M x).T := by
    simp only [Entries.T]
    rational_at
  have hQ : RationalAt p fun x ↦ entryQ β γ (M x) := by
    simp only [entryQ, Entries.N, entryG, entryS, Entries.P]
    rational_at
  have hdet : RationalAt p fun x ↦ (M x).det := by
    simp only [Entries.det]
    rational_at
  have hguard : RationalAt p fun x ↦ guard β γ (M x) := by
    simp only [guard]
    exact (((((h32.mul hS).mul hN).mul hG).mul hQ).mul hE).mul hdet
  refine ⟨hguard, fun h0 ↦ ?_⟩
  simp only [guard, mul_ne_zero_iff] at h0
  obtain ⟨⟨⟨⟨⟨⟨e32, eS⟩, eN⟩, eG⟩, eQ⟩, eE⟩, -⟩ := h0
  simp only [solve]
  exact ⟨⟨((hS.mul hN).mul hG).div ((cβ.mul cγ).mul hQ) (mul_ne_zero (mul_ne_zero hβ hγ) eQ),
      ((h21.mul hN).mul hG).div (cγ.mul hQ) (mul_ne_zero hγ eQ),
      ((hS.mul hΔ).mul hG).div ((cβ.mul cγ).mul hQ) (mul_ne_zero (mul_ne_zero hβ hγ) eQ)⟩,
    ⟨(((cγ.mul h32).mul hS).mul hP).neg.div (cβ.mul (hN.mul hG))
        (mul_ne_zero hβ (mul_ne_zero eN eG)), h31,
      ((h32.mul hS).mul hE).div (cβ.mul hQ) (mul_ne_zero hβ eQ)⟩,
    (((cβ.mul cγ).mul hT).mul hQ).div ((hS.mul hG).mul hE)
      (mul_ne_zero (mul_ne_zero eS eG) eE),
    (cβ.mul hQ).div (hS.mul hE) (mul_ne_zero eS eE),
    ((cβ.mul h33).mul hQ).div ((h32.mul hS).mul hE) (mul_ne_zero (mul_ne_zero e32 eS) eE)⟩

/-- Rational dependence of a label `(b, c, d)`: all three coordinates are rational. The local
map preserves it on its domain. -/
def rationalLocal (σ : Type*) (β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0) :
    RationalLocal σ K (localMap β γ) (Domain β γ) where
  Rat p f := RationalAt p (fun x ↦ (f x).1) ∧ RationalAt p (fun x ↦ (f x).2.1) ∧
    RationalAt p (fun x ↦ (f x).2.2)
  map h₁ h₂ h₃ hdom :=
    (rationalAt_solve β γ hβ hγ (rationalEntriesAt_reverse β γ h₁.1 h₁.2.1 h₁.2.2 h₂.1 h₂.2.1
      h₂.2.2 h₃.1 h₃.2.1 h₃.2.2)).2 hdom
  domain h₁ h₂ h₃ hdom :=
    (rationalAt_solve β γ hβ hγ (rationalEntriesAt_reverse β γ h₁.1 h₁.2.1 h₁.2.2 h₂.1 h₂.2.1
      h₂.2.2 h₃.1 h₃.2.1 h₃.2.2)).1.nearAt_ne_zero hdom
  separated := by
    intro p f g hf hg hne
    by_cases h1 : (f p).1 = (g p).1
    · by_cases h2 : (f p).2.1 = (g p).2.1
      · have h3 : (f p).2.2 ≠ (g p).2.2 := fun h3 ↦ hne (Prod.ext h1 (Prod.ext h2 h3))
        exact (hf.2.2.nearAt_ne hg.2.2 h3).mono fun x hx he ↦
          hx (congrArg (fun t : Label K ↦ t.2.2) he)
      · exact (hf.2.1.nearAt_ne hg.2.1 h2).mono fun x hx he ↦
          hx (congrArg (fun t : Label K ↦ t.2.1) he)
    · exact (hf.1.nearAt_ne hg.1 h1).mono fun x hx he ↦ hx (congrArg Prod.fst he)

theorem ratState_coordState (β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0) (p : Fin 6 × Fin 3 → K) :
    (rationalLocal (Fin 6 × Fin 3) β γ hβ hγ).RatState p coordState :=
  fun k ↦ ⟨RationalAt.coord p (k, 0), RationalAt.coord p (k, 1), RationalAt.coord p (k, 2)⟩

end Rational

/-! ### Generic uniqueness in both directions -/

/-- The guard of the local map as a polynomial in the nine input coordinates. -/
noncomputable def guardPoly (β γ : K) : MvPolynomial (Fin 3 × Fin 3) K :=
  guard (C β) (C γ) (reverse (C β) (C γ) coordPolys)

/-- The guard of the inverse local map as a polynomial in the nine output coordinates. -/
noncomputable def invGuardPoly (β γ : K) : MvPolynomial (Fin 3 × Fin 3) K :=
  guard (C γ) (C β) (forward (C β) (C γ) coordPolys).tr

theorem eval_guardPoly (β γ : K) (x : Fin 3 × Fin 3 → K) :
    eval x (guardPoly β γ) = guard β γ (reverse β γ (coordTriple x)) := by
  simp [guardPoly, coordPolys, coordTriple, labelOf, reverse, guard, entryQ, Entries.N, entryG,
    entryS, Entries.P, Entries.E, Entries.Δ, Entries.det]

theorem eval_invGuardPoly (β γ : K) (x : Fin 3 × Fin 3 → K) :
    eval x (invGuardPoly β γ) = guard γ β (forward β γ (coordTriple x)).tr := by
  simp [invGuardPoly, coordPolys, coordTriple, labelOf, forward, Entries.tr, guard, entryQ,
    Entries.N, entryG, entryS, Entries.P, Entries.E, Entries.Δ, Entries.det]

/-- A test input: the labels `(0, 1/β, 1), (-1/β, 0, β), (-γ, β, 0)`. -/
def testTriple (β γ : K) : Triple (Label K) := ((0, 1 / β, 1), (-1 / β, 0, β), (-γ, β, 0))

/-- The guard at the test input is `-β⁴ γ⁹`: its seven factors are
`β, -γ/β, 1, -βγ², -βγ², -βγ², -βγ²`. -/
theorem guard_reverse_testTriple (β γ : K) (hβ : β ≠ 0) :
    guard β γ (reverse β γ (testTriple β γ)) = -(β ^ 4 * γ ^ 9) := by
  simp only [testTriple, reverse, guard, entryQ, Entries.N, entryG, entryS, Entries.P,
    Entries.E, Entries.Δ, Entries.det]
  field_simp
  ring

theorem guard_reverse_testTriple_ne_zero (β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0) :
    guard β γ (reverse β γ (testTriple β γ)) ≠ 0 := by
  rw [guard_reverse_testTriple β γ hβ]
  exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hβ) (pow_ne_zero _ hγ))

/-- The coordinates of the test input. -/
def testPoint (β γ : K) : Fin 3 × Fin 3 → K := fun i ↦
  (![![0, 1 / β, 1], ![-1 / β, 0, β], ![-γ, β, 0]] : Fin 3 → Fin 3 → K) i.1 i.2

/-- The coordinates of the test output: the test input for `(γ, β)` with `b` and `c`
exchanged. -/
def invTestPoint (β γ : K) : Fin 3 × Fin 3 → K := fun i ↦
  (![![1 / γ, 0, 1], ![0, -1 / γ, γ], ![γ, -β, 0]] : Fin 3 → Fin 3 → K) i.1 i.2

theorem coordTriple_testPoint (β γ : K) : coordTriple (testPoint β γ) = testTriple β γ := rfl

theorem coordTriple_invTestPoint (β γ : K) :
    coordTriple (invTestPoint β γ) = swapTriple (testTriple γ β) := rfl

/-- For `β ≠ 0` and `γ ≠ 0` the guard is a nonzero polynomial, over every field. -/
theorem guardPoly_ne_zero (β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0) : guardPoly β γ ≠ 0 := by
  intro h
  have he := congrArg (eval (testPoint β γ)) h
  rw [eval_guardPoly, map_zero, coordTriple_testPoint] at he
  exact guard_reverse_testTriple_ne_zero β γ hβ hγ he

/-- For `β ≠ 0` and `γ ≠ 0` the inverse guard is a nonzero polynomial, over every field. -/
theorem invGuardPoly_ne_zero (β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0) : invGuardPoly β γ ≠ 0 := by
  intro h
  have he := congrArg (eval (invTestPoint β γ)) h
  rw [eval_invGuardPoly, map_zero, coordTriple_invTestPoint, ← reverse_eq_tr] at he
  exact guard_reverse_testTriple_ne_zero γ β hγ hβ he

/-- **Generic uniqueness of the output.** Over every field, for `β ≠ 0`, `γ ≠ 0` and generic
input, the three input blocks are invertible, the original local equation holds exactly for
the output `localMap β γ` among all candidate outputs, and the three output blocks are
invertible. -/
theorem generically_local_iff (β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0) :
    Generically fun x : Fin 3 × Fin 3 → K ↦
      ((block β γ (coordTriple x).1).det ≠ 0 ∧ (block β γ (coordTriple x).2.1).det ≠ 0 ∧
        (block β γ (coordTriple x).2.2).det ≠ 0) ∧
      (∀ q' : Triple (Label K),
        LocalEquation (block β γ) (coordTriple x) q' ↔ q' = localMap β γ (coordTriple x)) ∧
      ((block β γ (localMap β γ (coordTriple x)).1).det ≠ 0 ∧
        (block β γ (localMap β γ (coordTriple x)).2.1).det ≠ 0 ∧
        (block β γ (localMap β γ (coordTriple x)).2.2).det ≠ 0) :=
  ⟨guardPoly β γ, guardPoly_ne_zero β γ hβ hγ, fun x hx ↦
    have hd : Domain β γ (coordTriple x) := by rw [Domain, ← eval_guardPoly]; exact hx
    ⟨det_ne_zero_of_domain β γ _ hd, local_iff β γ hβ hγ _ hd,
      localMap_det_ne_zero β γ hβ hγ _ hd⟩⟩

/-- **Generic uniqueness of the input.** Over every field, for `β ≠ 0`, `γ ≠ 0` and generic
output, the three output blocks are invertible, the original local equation holds exactly for
the input `invMap β γ` among all candidate inputs, and the three input blocks are invertible. -/
theorem generically_inverse_local_iff (β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0) :
    Generically fun x : Fin 3 × Fin 3 → K ↦
      ((block β γ (coordTriple x).1).det ≠ 0 ∧ (block β γ (coordTriple x).2.1).det ≠ 0 ∧
        (block β γ (coordTriple x).2.2).det ≠ 0) ∧
      (∀ q : Triple (Label K),
        LocalEquation (block β γ) q (coordTriple x) ↔ q = invMap β γ (coordTriple x)) ∧
      ((block β γ (invMap β γ (coordTriple x)).1).det ≠ 0 ∧
        (block β γ (invMap β γ (coordTriple x)).2.1).det ≠ 0 ∧
        (block β γ (invMap β γ (coordTriple x)).2.2).det ≠ 0) :=
  ⟨invGuardPoly β γ, invGuardPoly_ne_zero β γ hβ hγ, fun x hx ↦
    have hd : InvDomain β γ (coordTriple x) := by
      rw [InvDomain, ← eval_invGuardPoly]; exact hx
    ⟨det_ne_zero_of_invDomain β γ _ hd, inverse_local_iff β γ hβ hγ _ hd,
      invMap_det_ne_zero β γ hβ hγ _ hd⟩⟩

/-! ### The polynomial family on `𝔸³` -/

/-- The polynomial family `[[β b + γ c, b], [c, d]]` in the coordinates `b = X 0`, `c = X 1`,
`d = X 2`. -/
noncomputable def polyBlock (β γ : K) : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3) K) :=
  !![C β * X 0 + C γ * X 1, X 0; X 1, X 2]

/-- The determinant `(β b + γ c) d - b c` is a nonzero polynomial for all `β, γ`: its value at
`(1, 1, 0)` is `-1`. -/
theorem polyBlock_det_ne_zero (β γ : K) : (polyBlock β γ).det ≠ 0 := by
  intro h
  have he := congrArg (eval (![1, 1, 0] : Fin 3 → K)) h
  simp [polyBlock, Matrix.det_fin_two] at he

/-- The polynomial family evaluates to `block β γ`. -/
theorem evalBlock_polyBlock (β γ : K) (v : Fin 3 → K) :
    evalBlock (polyBlock β γ) v = block β γ (tripleEquiv K v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [evalBlock, polyBlock, block]

/-- The local equation of the polynomial family is the local equation of `block β γ` on
labels in `K × K × K`. -/
theorem localEquation_polyBlock (β γ : K) (q q' : Triple (Fin 3 → K)) :
    LocalEquation (evalBlock (polyBlock β γ)) q q' ↔
      LocalEquation (block β γ) (mapTriple (tripleEquiv K) q) (mapTriple (tripleEquiv K) q') := by
  simp only [LocalEquation, evalBlock_polyBlock, mapTriple]

/-- The explicit local map of the family on labels `Fin 3 → K`. -/
def polyMap (β γ : K) : Triple (Fin 3 → K) → Triple (Fin 3 → K) :=
  conjMap (tripleEquiv K) (localMap β γ)

/-- The explicit inverse local map of the family on labels `Fin 3 → K`. -/
def polyInvMap (β γ : K) : Triple (Fin 3 → K) → Triple (Fin 3 → K) :=
  conjMap (tripleEquiv K) (invMap β γ)

/-- **Generic uniqueness of the output for the polynomial family.** Over every field and for
`β ≠ 0`, `γ ≠ 0`: for generic input in `(𝔸³)³`, a candidate output solves the original local
equation of `polyBlock β γ` exactly when it equals `polyMap β γ` of the input. -/
theorem generically_poly_local_iff (β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0) :
    Generically fun x : Fin 3 × Fin 3 → K ↦
      ∀ q' : Triple (Fin 3 → K),
        LocalEquation (evalBlock (polyBlock β γ)) (tripleOf x) q' ↔
          q' = polyMap β γ (tripleOf x) := by
  refine (generically_local_iff β γ hβ hγ).mono fun x hx q' ↦ ?_
  rw [localEquation_polyBlock, polyMap, eq_conjMap_iff]
  exact hx.2.1 _

/-- **Generic uniqueness of the input for the polynomial family.** Over every field and for
`β ≠ 0`, `γ ≠ 0`: for generic output in `(𝔸³)³`, a candidate input solves the original local
equation of `polyBlock β γ` exactly when it equals `polyInvMap β γ` of the output. -/
theorem generically_poly_inverse_local_iff (β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0) :
    Generically fun x : Fin 3 × Fin 3 → K ↦
      ∀ q : Triple (Fin 3 → K),
        LocalEquation (evalBlock (polyBlock β γ)) q (tripleOf x) ↔
          q = polyInvMap β γ (tripleOf x) := by
  refine (generically_inverse_local_iff β γ hβ hγ).mono fun x hx q ↦ ?_
  rw [localEquation_polyBlock, polyInvMap, eq_conjMap_iff]
  exact hx.2.1 _

end IntegrableSystems.Simplex.QuickOpen.Hyperplane
