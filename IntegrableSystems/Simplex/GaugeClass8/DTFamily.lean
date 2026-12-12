module

public import IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
public import Mathlib.Tactic

/-!
# The hyperplane family `dT`: `a = b + g c` inside `{d = 0}`

The label variety is `K²` with coordinates `(b, c)`, and the shared block is

    A_g(b, c) = [[b + g c, b], [c, 0]],

a polynomial parametrization of the plane `a = b + g c` in the coordinate hyperplane `{d = 0}` of
`GL₂` (Newton polytope `T` of `docs/conjectures/s-rigid-hyperplanes.md`, §3). Its determinant is
`-b c`.

For blocks with zero `(2,2)` entry both triple products have the same six possibly nonzero
entries, in positions `(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)`:

    A₁₂(u) A₁₃(v) A₂₃(w) = forward g (u, v, w),   A₂₃(z) A₁₃(y) A₁₂(x) = reverse g (x, y, z).

`solve g` and `solveRev g` are explicit rational inverses of `forward g` and `reverse g`.

Main results, for every field `K` and every `g ≠ 0`:

* `localEquation_iff`: the local equation says `forward g q' = reverse g q`.
* `local_iff`: for every input in `Domain g`, a candidate output solves the local equation if and
  only if it equals `localMap g` of the input.
* `inverse_local_iff`: for every output in `InvDomain g`, a candidate input solves the local
  equation if and only if it equals `invMap g` of the output.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass8.DT

open Matrix
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge

/-- A label is a pair `(b, c)`; the block is `[[b + g c, b], [c, 0]]`. -/
abbrev Label (K : Type*) := K × K

/-- The six entries of a `3 × 3` matrix in positions `(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)`. -/
@[ext]
structure Entries (K : Type*) where
  /-- Entry `(1,1)`. -/
  e11 : K
  /-- Entry `(1,2)`. -/
  e12 : K
  /-- Entry `(1,3)`. -/
  e13 : K
  /-- Entry `(2,1)`. -/
  e21 : K
  /-- Entry `(2,2)`. -/
  e22 : K
  /-- Entry `(3,1)`. -/
  e31 : K

section Polynomial

variable {R : Type*} [CommRing R] (g : R)

namespace Entries

variable (M : Entries R)

/-- `e11 - g e21`; equals `b₁ a₂` on forward products. -/
def P : R := M.e11 - g * M.e21

/-- Equals `g b₁ c₁ c₃ a₂` on forward products. -/
def S : R := M.e12 * M.e21 - M.e11 * M.e22 - M.e13 * M.e21

/-- Equals `b₁ c₁ c₃ a₂²` on forward products. -/
def W : R := M.P g * M.e22 + M.e31 * M.S

/-- The polynomial whose nonvanishing defines the domain of `solve`. -/
def guard : R := M.e21 * M.P g * M.S * M.W g * (M.e13 * M.e22 * M.e31)

/-- Equals `n₁₁ - n₁₂ = g c₁ a₂` on reverse products. -/
def Q : R := M.e11 - M.e12

/-- Equals `-b₁ b₃ c₁ a₂` on reverse products. -/
def Kq : R := g * M.e12 * M.e31 + M.e11 * M.e22 - M.e12 * M.e21

/-- Equals `-b₁ b₃ c₁ a₂²` on reverse products. -/
def L : R :=
  g * M.e12 * M.e13 * M.e31 + M.e11 * M.e13 * M.e22 - M.e11 * M.e22 - M.e12 * M.e13 * M.e21 +
    M.e12 * M.e22

/-- The polynomial whose nonvanishing defines the domain of `solveRev`. -/
def rguard : R := M.e12 * M.Q * M.Kq g * M.L g * (M.e13 * M.e22 * M.e31)

end Entries

/-- The `a`-entry of a block. -/
def alpha (l : R × R) : R := l.1 + g * l.2

/-- The entries of `A₁₂(u) A₁₃(v) A₂₃(w)`. -/
def forward : (R × R) × (R × R) × (R × R) → Entries R
  | ((b1, c1), (b2, c2), (b3, c3)) =>
    { e11 := (b1 + g * c1) * (b2 + g * c2)
      e12 := b1 * (b3 + g * c3) + (b1 + g * c1) * b2 * c3
      e13 := b1 * b3
      e21 := c1 * (b2 + g * c2)
      e22 := c1 * b2 * c3
      e31 := c2 }

/-- The entries of `A₂₃(z) A₁₃(y) A₁₂(x)`. -/
def reverse : (R × R) × (R × R) × (R × R) → Entries R
  | ((b1, c1), (b2, c2), (b3, c3)) =>
    { e11 := (b1 + g * c1) * (b2 + g * c2)
      e12 := (b2 + g * c2) * b1
      e13 := b2
      e21 := (b3 + g * c3) * c1 + b3 * c2 * (b1 + g * c1)
      e22 := b3 * c2 * b1
      e31 := c3 * c1 }

/-- Minus the determinant of a block, as a polynomial in its label. -/
def blockDet (l : R × R) : R := l.1 * l.2

theorem prod_forward (u v w : R × R) :
    (forward g (u, v, w)).e13 * (forward g (u, v, w)).e22 * (forward g (u, v, w)).e31 =
      blockDet u * blockDet v * blockDet w := by
  obtain ⟨b1, c1⟩ := u
  obtain ⟨b2, c2⟩ := v
  obtain ⟨b3, c3⟩ := w
  simp only [forward, blockDet]
  ring

theorem prod_reverse (x y z : R × R) :
    (reverse g (x, y, z)).e13 * (reverse g (x, y, z)).e22 * (reverse g (x, y, z)).e31 =
      blockDet x * blockDet y * blockDet z := by
  obtain ⟨b1, c1⟩ := x
  obtain ⟨b2, c2⟩ := y
  obtain ⟨b3, c3⟩ := z
  simp only [reverse, blockDet]
  ring

end Polynomial

variable {K : Type*} [Field K] (g : K)

/-- The block `[[b + g c, b], [c, 0]]`. -/
def block (l : Label K) : Matrix (Fin 2) (Fin 2) K :=
  !![l.1 + g * l.2, l.1; l.2, 0]

theorem block_det (l : Label K) : (block g l).det = -blockDet l := by
  simp [block, Matrix.det_fin_two, blockDet]

theorem block_det_ne_zero {l : Label K} (h : blockDet l ≠ 0) : (block g l).det ≠ 0 := by
  rw [block_det]
  exact neg_ne_zero.mpr h

/-- The explicit rational inverse of `forward g`. -/
def solve (M : Entries K) : Triple (Label K) :=
  ((M.P g * M.S / (g * M.W g), M.e21 * M.S / (g * M.W g)),
    (g * M.P g * M.e22 / M.S, M.e31),
    (g * M.e13 * M.W g / (M.P g * M.S), M.W g / (M.e21 * M.P g)))

/-- The explicit rational inverse of `reverse g`. -/
def solveRev (M : Entries K) : Triple (Label K) :=
  ((M.e12 * M.Kq g / M.L g, M.Q * M.Kq g / (g * M.L g)),
    (M.e13, -(M.e22 * M.Q) / (g * M.Kq g)),
    (-(g * M.L g) / (M.e12 * M.Q), g * M.e31 * M.L g / (M.Q * M.Kq g)))

/-- The explicit rational local map: the output for input `q`. -/
def localMap (q : Triple (Label K)) : Triple (Label K) := solve g (reverse g q)

/-- The explicit rational inverse local map: the input for output `q'`. -/
def invMap (q' : Triple (Label K)) : Triple (Label K) := solveRev g (forward g q')

/-- The domain of the local map: a principal open subset of `K⁶`. -/
def Domain (q : Triple (Label K)) : Prop := (reverse g q).guard g ≠ 0

/-- The domain of the inverse local map: a principal open subset of `K⁶`. -/
def InvDomain (q' : Triple (Label K)) : Prop := (forward g q').rguard g ≠ 0

private theorem forward_product (b1 c1 b2 c2 b3 c3 : K) :
    emb12 (block g (b1, c1)) * emb13 (block g (b2, c2)) * emb23 (block g (b3, c3)) =
      !![(b1 + g * c1) * (b2 + g * c2), b1 * (b3 + g * c3) + (b1 + g * c1) * b2 * c3, b1 * b3;
        c1 * (b2 + g * c2), c1 * b2 * c3, 0;
        c2, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem reverse_product (b1 c1 b2 c2 b3 c3 : K) :
    emb23 (block g (b3, c3)) * emb13 (block g (b2, c2)) * emb12 (block g (b1, c1)) =
      !![(b1 + g * c1) * (b2 + g * c2), (b2 + g * c2) * b1, b2;
        (b3 + g * c3) * c1 + b3 * c2 * (b1 + g * c1), b3 * c2 * b1, 0;
        c3 * c1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- The original local equation says that the two triple products have the same six entries in
positions `(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)`; the other three entries vanish on both
sides. -/
theorem localEquation_iff (q q' : Triple (Label K)) :
    LocalEquation (block g) q q' ↔ forward g q' = reverse g q := by
  obtain ⟨⟨b1, c1⟩, ⟨b2, c2⟩, ⟨b3, c3⟩⟩ := q
  obtain ⟨⟨e1, f1⟩, ⟨e2, f2⟩, ⟨e3, f3⟩⟩ := q'
  rw [LocalEquation, forward_product, reverse_product]
  simp only [forward, reverse, Entries.mk.injEq]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using congrArg (fun M ↦ M 0 0) h
    · simpa using congrArg (fun M ↦ M 0 1) h
    · simpa using congrArg (fun M ↦ M 0 2) h
    · simpa using congrArg (fun M ↦ M 1 0) h
    · simpa using congrArg (fun M ↦ M 1 1) h
    · simpa using congrArg (fun M ↦ M 2 0) h
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    rw [h1, h2, h3, h4, h5, h6]

variable {g}

/-- On the principal open set of the guard, `solve g` is a right inverse of `forward g`. -/
theorem forward_solve (hg : g ≠ 0) {M : Entries K} (hM : M.guard g ≠ 0) :
    forward g (solve g M) = M := by
  simp only [Entries.guard, mul_ne_zero_iff] at hM
  obtain ⟨⟨⟨⟨h21, hP⟩, hS⟩, hW⟩, ⟨h13, h22⟩, h31⟩ := hM
  have hW' : M.W g = M.P g * M.e22 + M.e31 * M.S := rfl
  have hP' : M.P g = M.e11 - g * M.e21 := rfl
  have hS' : M.S = M.e12 * M.e21 - M.e11 * M.e22 - M.e13 * M.e21 := rfl
  -- the `a`-entries of the three output blocks
  have ha1 : M.P g * M.S / (g * M.W g) + g * (M.e21 * M.S / (g * M.W g)) =
      M.e11 * M.S / (g * M.W g) := by
    rw [hP']
    field_simp
    ring
  have ha2 : g * M.P g * M.e22 / M.S + g * M.e31 = g * M.W g / M.S := by
    rw [hW']
    field_simp
  have ha3 : g * M.e13 * M.W g / (M.P g * M.S) + g * (M.W g / (M.e21 * M.P g)) =
      g * M.W g * (M.e12 * M.e21 - M.e11 * M.e22) / (M.P g * M.S * M.e21) := by
    field_simp
    rw [hS']
    ring
  refine Entries.ext ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [solve, forward]
    rw [ha1, ha2]
    field_simp
  · simp only [solve, forward]
    rw [ha1, ha3]
    field_simp
    ring
  · simp only [solve, forward]
    field_simp
  · simp only [solve, forward]
    rw [ha2]
    field_simp
  · simp only [solve, forward]
    field_simp
  · rfl

/-- On the principal open set of the guard, `solve g` is a left inverse of `forward g`.
The triple `q'` is arbitrary: no invertibility of its blocks is assumed. -/
theorem solve_forward (hg : g ≠ 0) (q' : Triple (Label K)) (h : (forward g q').guard g ≠ 0) :
    solve g (forward g q') = q' := by
  obtain ⟨⟨b1, c1⟩, ⟨b2, c2⟩, ⟨b3, c3⟩⟩ := q'
  generalize hM : forward g ((b1, c1), (b2, c2), (b3, c3)) = M at h
  set a2 := b2 + g * c2
  have e13 : M.e13 = b1 * b3 := by rw [← hM]; rfl
  have e21 : M.e21 = c1 * a2 := by rw [← hM]; rfl
  have e22 : M.e22 = c1 * b2 * c3 := by rw [← hM]; rfl
  have e31 : M.e31 = c2 := by rw [← hM]; rfl
  have eP : M.P g = b1 * a2 := by
    rw [← hM]
    simp only [Entries.P, forward, a2]
    ring
  have eS : M.S = g * b1 * c1 * c3 * a2 := by
    rw [← hM]
    simp only [Entries.S, forward, a2]
    ring
  have eW : M.W g = b1 * c1 * c3 * a2 ^ 2 := by
    rw [Entries.W, eP, eS, e22, e31]
    simp only [a2]
    ring
  simp only [Entries.guard, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨h21, hP⟩, hS⟩, hW⟩, -⟩ := h
  simp only [solve, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (div_eq_iff (mul_ne_zero hg hW)).mpr ?_
    rw [eP, eS, eW]
    ring
  · refine (div_eq_iff (mul_ne_zero hg hW)).mpr ?_
    rw [e21, eS, eW]
    ring
  · refine (div_eq_iff hS).mpr ?_
    rw [eP, e22, eS]
    ring
  · exact e31
  · refine (div_eq_iff (mul_ne_zero hP hS)).mpr ?_
    rw [e13, eW, eP, eS]
    ring
  · refine (div_eq_iff (mul_ne_zero h21 hP)).mpr ?_
    rw [eW, e21, eP]
    ring

/-- On the principal open set of `rguard`, `solveRev g` is a right inverse of `reverse g`. -/
theorem reverse_solveRev (hg : g ≠ 0) {M : Entries K} (hM : M.rguard g ≠ 0) :
    reverse g (solveRev g M) = M := by
  simp only [Entries.rguard, mul_ne_zero_iff] at hM
  obtain ⟨⟨⟨⟨h12, hQ⟩, hK⟩, hL⟩, ⟨h13, h22⟩, h31⟩ := hM
  have hQ' : M.Q = M.e11 - M.e12 := rfl
  have hK' : M.Kq g = g * M.e12 * M.e31 + M.e11 * M.e22 - M.e12 * M.e21 := rfl
  have hL' : M.L g = g * M.e12 * M.e13 * M.e31 + M.e11 * M.e13 * M.e22 - M.e11 * M.e22 -
      M.e12 * M.e13 * M.e21 + M.e12 * M.e22 := rfl
  have ha2 : M.e13 + g * (-(M.e22 * M.Q) / (g * M.Kq g)) = M.L g / M.Kq g := by
    field_simp
    rw [hL', hK', hQ']
    ring
  have ha1 : M.e12 * M.Kq g / M.L g + g * (M.Q * M.Kq g / (g * M.L g)) =
      M.e11 * M.Kq g / M.L g := by
    field_simp
    rw [hQ']
    ring
  have ha3 : -(g * M.L g) / (M.e12 * M.Q) + g * (g * M.e31 * M.L g / (M.Q * M.Kq g)) =
      g * M.L g * (M.e12 * M.e21 - M.e11 * M.e22) / (M.e12 * M.Q * M.Kq g) := by
    field_simp
    rw [hK']
    ring
  refine Entries.ext ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [solveRev, reverse]
    rw [ha1, ha2]
    field_simp
  · simp only [solveRev, reverse]
    rw [ha2]
    field_simp
  · rfl
  · simp only [solveRev, reverse]
    rw [ha1, ha3]
    field_simp
    ring
  · simp only [solveRev, reverse]
    field_simp
  · simp only [solveRev, reverse]
    field_simp

/-- On the principal open set of `rguard`, `solveRev g` is a left inverse of `reverse g`. -/
theorem solveRev_reverse (hg : g ≠ 0) (q : Triple (Label K)) (h : (reverse g q).rguard g ≠ 0) :
    solveRev g (reverse g q) = q := by
  obtain ⟨⟨b1, c1⟩, ⟨b2, c2⟩, ⟨b3, c3⟩⟩ := q
  generalize hM : reverse g ((b1, c1), (b2, c2), (b3, c3)) = M at h
  set a2 := b2 + g * c2
  have e12 : M.e12 = a2 * b1 := by rw [← hM]; rfl
  have e13 : M.e13 = b2 := by rw [← hM]; rfl
  have e22 : M.e22 = b3 * c2 * b1 := by rw [← hM]; rfl
  have e31 : M.e31 = c3 * c1 := by rw [← hM]; rfl
  have eQ : M.Q = g * c1 * a2 := by
    rw [← hM]
    simp only [Entries.Q, reverse, a2]
    ring
  have eK : M.Kq g = -(b1 * b3 * c1 * a2) := by
    rw [← hM]
    simp only [Entries.Kq, reverse, a2]
    ring
  have eL : M.L g = -(b1 * b3 * c1 * a2 ^ 2) := by
    rw [← hM]
    simp only [Entries.L, reverse, a2]
    ring
  simp only [Entries.rguard, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨h12, hQ⟩, hK⟩, hL⟩, -⟩ := h
  simp only [solveRev, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨e13, ?_⟩, ?_, ?_⟩
  · refine (div_eq_iff hL).mpr ?_
    rw [e12, eK, eL]
    ring
  · refine (div_eq_iff (mul_ne_zero hg hL)).mpr ?_
    rw [eQ, eK, eL]
    ring
  · refine (div_eq_iff (mul_ne_zero hg hK)).mpr ?_
    rw [e22, eQ, eK]
    ring
  · refine (div_eq_iff (mul_ne_zero h12 hQ)).mpr ?_
    rw [eL, e12, eQ]
    ring
  · refine (div_eq_iff (mul_ne_zero hQ hK)).mpr ?_
    rw [e31, eL, eQ, eK]
    ring

/-- Generic local uniqueness of the output, pointwise form: for every input in the domain, the
original local equation holds exactly for the explicit output, among all candidate outputs. -/
theorem local_iff (hg : g ≠ 0) (q : Triple (Label K)) (hq : Domain g q) (q' : Triple (Label K)) :
    LocalEquation (block g) q q' ↔ q' = localMap g q := by
  rw [localEquation_iff]
  constructor
  · intro h
    rw [localMap, ← h]
    exact (solve_forward hg q' (h ▸ hq)).symm
  · rintro rfl
    exact forward_solve hg hq

/-- Generic local uniqueness of the input, pointwise form. -/
theorem inverse_local_iff (hg : g ≠ 0) (q' : Triple (Label K)) (hq' : InvDomain g q')
    (q : Triple (Label K)) :
    LocalEquation (block g) q q' ↔ q = invMap g q' := by
  rw [localEquation_iff]
  constructor
  · intro h
    rw [invMap, h]
    exact (solveRev_reverse hg q (h ▸ hq')).symm
  · rintro rfl
    exact (reverse_solveRev hg hq').symm

/-- All three input blocks are invertible on the domain. -/
theorem det_ne_zero_of_domain (q : Triple (Label K)) (hq : Domain g q) :
    (block g q.1).det ≠ 0 ∧ (block g q.2.1).det ≠ 0 ∧ (block g q.2.2).det ≠ 0 := by
  obtain ⟨x, y, z⟩ := q
  have h := right_ne_zero_of_mul hq
  rw [prod_reverse] at h
  exact ⟨block_det_ne_zero g (left_ne_zero_of_mul (left_ne_zero_of_mul h)),
    block_det_ne_zero g (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    block_det_ne_zero g (right_ne_zero_of_mul h)⟩

/-- All three output blocks are invertible on the domain. -/
theorem localMap_det_ne_zero (hg : g ≠ 0) (q : Triple (Label K)) (hq : Domain g q) :
    (block g (localMap g q).1).det ≠ 0 ∧ (block g (localMap g q).2.1).det ≠ 0 ∧
      (block g (localMap g q).2.2).det ≠ 0 := by
  have h := right_ne_zero_of_mul hq
  have hf : forward g (localMap g q) = reverse g q := forward_solve hg hq
  rw [← hf] at h
  generalize localMap g q = t at h ⊢
  obtain ⟨u, v, w⟩ := t
  rw [prod_forward] at h
  exact ⟨block_det_ne_zero g (left_ne_zero_of_mul (left_ne_zero_of_mul h)),
    block_det_ne_zero g (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    block_det_ne_zero g (right_ne_zero_of_mul h)⟩

/-- All three output blocks are invertible on the inverse domain. -/
theorem det_ne_zero_of_invDomain (q' : Triple (Label K)) (hq' : InvDomain g q') :
    (block g q'.1).det ≠ 0 ∧ (block g q'.2.1).det ≠ 0 ∧ (block g q'.2.2).det ≠ 0 := by
  obtain ⟨u, v, w⟩ := q'
  have h := right_ne_zero_of_mul hq'
  rw [prod_forward] at h
  exact ⟨block_det_ne_zero g (left_ne_zero_of_mul (left_ne_zero_of_mul h)),
    block_det_ne_zero g (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    block_det_ne_zero g (right_ne_zero_of_mul h)⟩

/-- All three input blocks are invertible on the inverse domain. -/
theorem invMap_det_ne_zero (hg : g ≠ 0) (q' : Triple (Label K)) (hq' : InvDomain g q') :
    (block g (invMap g q').1).det ≠ 0 ∧ (block g (invMap g q').2.1).det ≠ 0 ∧
      (block g (invMap g q').2.2).det ≠ 0 := by
  have h := right_ne_zero_of_mul hq'
  have hf : reverse g (invMap g q') = forward g q' := reverse_solveRev hg hq'
  rw [← hf] at h
  generalize invMap g q' = t at h ⊢
  obtain ⟨x, y, z⟩ := t
  rw [prod_reverse] at h
  exact ⟨block_det_ne_zero g (left_ne_zero_of_mul (left_ne_zero_of_mul h)),
    block_det_ne_zero g (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    block_det_ne_zero g (right_ne_zero_of_mul h)⟩

end IntegrableSystems.Simplex.GaugeClass8.DT
