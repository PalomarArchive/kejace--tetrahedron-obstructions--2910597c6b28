module

public import IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
public import Mathlib.Tactic

/-!
# The hyperplane family `bQ`: `a d = d + g c + e c d` inside `{b = 0}`

The label variety is `K²` with coordinates `(t, d)`, and the shared block is

    A_{g,e}(t, d) = [[1 + g t + e t d, 0], [t d, d]],

a polynomial parametrization of the surface `a d = d + g c + e c d` in the coordinate hyperplane
`{b = 0}` of `GL₂` (Newton polytope `Q` of `docs/conjectures/s-rigid-hyperplanes.md`); the inverse
chart is `t = c / d`. Its determinant is `(1 + g t + e t d) d`. On the curve `e = -1 - g` this is
the family `X_g` of `GaugeClass7/Tri*.lean`.

For lower triangular blocks both triple products are lower triangular, with the six possibly
nonzero entries in positions `(1,1), (2,1), (2,2), (3,1), (3,2), (3,3)`:

    A₁₂(u) A₁₃(v) A₂₃(w) = forward g e (u, v, w),   A₂₃(z) A₁₃(y) A₁₂(x) = reverse g e (x, y, z).

`solve g e` and `solveRev g e` are explicit rational inverses of `forward g e` and `reverse g e`
(`scripts/cas/gauge_class8/bq_lean_forms.py`).

Main results, for every field `K`, every `g ≠ 0` and (for the inverse map) every `e ≠ 0`:

* `localEquation_iff`: the local equation says `forward g e q' = reverse g e q`.
* `local_iff`: for every input in `Domain g e`, a candidate output solves the local equation if
  and only if it equals `localMap g e` of the input.
* `inverse_local_iff`: for every output in `InvDomain g e`, a candidate input solves the local
  equation if and only if it equals `invMap g e` of the output.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass8.BQ

open Matrix
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge

/-- A label is a pair `(t, d)`; the block is `[[1 + g t + e t d, 0], [t d, d]]`. -/
abbrev Label (K : Type*) := K × K

/-- The six entries of a lower triangular `3 × 3` matrix, in positions
`(1,1), (2,1), (2,2), (3,1), (3,2), (3,3)`. -/
@[ext]
structure Entries (K : Type*) where
  /-- Entry `(1,1)`. -/
  m11 : K
  /-- Entry `(2,1)`. -/
  m21 : K
  /-- Entry `(2,2)`. -/
  m22 : K
  /-- Entry `(3,1)`. -/
  m31 : K
  /-- Entry `(3,2)`. -/
  m32 : K
  /-- Entry `(3,3)`. -/
  m33 : K

section Polynomial

variable {R : Type*} [CommRing R] (g e : R)

namespace Entries

variable (M : Entries R)

/-- Equals `d₁ d₂ Φ` on forward products, with
`Φ = t₂ + g t₂ t₃ + e d₃ t₁ t₃ + e d₃ t₂ t₃ + e g d₃ t₁ t₂ t₃ + e² d₂ d₃ t₁ t₂ t₃`. -/
def U : R := M.m31 * M.m22 + e * M.m21 * M.m32

/-- Equals `g d₁ d₂ d₃ Φ` on forward products. -/
def N : R :=
  M.m22 * M.m33 * (M.m11 - 1 - e * M.m31 - e * M.m21) - g * M.m21 * (M.m33 + g * M.m32)

/-- Equals `g d₁ d₂² d₃ a₃ Φ` on forward products. -/
def V : R := g * M.U e * (M.m33 + g * M.m32) + e * M.m32 * M.N g e

/-- Equals `d₁ d₂² d₃ a₂ Φ` on forward products. -/
def Y : R := M.m33 * M.U e * (1 + e * M.m31) + M.m31 * M.N g e

/-- The polynomial whose nonvanishing defines the domain of `solve`. -/
def guard : R := M.U e * M.N g e * M.V g e * M.Y g e * (M.m11 * M.m22 * M.m33)

/-- Equals `d₁ d₂ d₃ t₂ a₁ a₃` on reverse products. -/
def Kr : R := M.m31 * M.m22 - M.m21 * M.m32

/-- Equals `d₁ d₃ a₃ Ψ` on reverse products, with
`Ψ = d₂ t₂ + g d₂ t₁ t₂ - g d₁ t₁ t₃ + e d₁ d₂ t₁ t₂`. -/
def Ur : R := M.Kr - g * M.m21 * M.m32

/-- Equals `e d₁ d₂ d₃ a₃ Ψ` on reverse products. -/
def Nr : R :=
  M.m22 * M.m33 * (M.m11 - 1) - g * M.Kr - g * M.m21 * M.m33 -
    e * M.m21 * M.m33 * (M.m22 - e * M.m32)

/-- Equals `e d₁² d₂ d₃² a₃ Ψ` on reverse products. -/
def Vr : R := e * M.Ur g * M.m33 * (M.m22 - e * M.m32) - g * M.m32 * M.Nr g e

/-- Equals `d₁² d₂ d₃² a₁ a₃² Ψ` on reverse products. -/
def Yr : R := M.m33 * M.Ur g * (M.m22 + g * M.m21) + M.m21 * M.Vr g e

/-- The polynomial whose nonvanishing defines the domain of `solveRev`. -/
def rguard : R := M.Ur g * M.Nr g e * M.Vr g e * M.Yr g e * (M.m11 * M.m22 * M.m33)

end Entries

/-- The entries of `A₁₂(u) A₁₃(v) A₂₃(w)`. -/
def forward : (R × R) × (R × R) × (R × R) → Entries R
  | ((t1, d1), (t2, d2), (t3, d3)) =>
    { m11 := (1 + g * t1 + e * t1 * d1) * (1 + g * t2 + e * t2 * d2)
      m21 := t1 * d1 * (1 + g * t2 + e * t2 * d2)
      m22 := d1 * (1 + g * t3 + e * t3 * d3)
      m31 := t2 * d2
      m32 := d2 * (t3 * d3)
      m33 := d2 * d3 }

/-- The entries of `A₂₃(z) A₁₃(y) A₁₂(x)`. -/
def reverse : (R × R) × (R × R) × (R × R) → Entries R
  | ((t1, d1), (t2, d2), (t3, d3)) =>
    { m11 := (1 + g * t2 + e * t2 * d2) * (1 + g * t1 + e * t1 * d1)
      m21 := (1 + g * t3 + e * t3 * d3) * (t1 * d1)
      m22 := (1 + g * t3 + e * t3 * d3) * d1
      m31 := t3 * d3 * (t1 * d1) + d3 * (t2 * d2) * (1 + g * t1 + e * t1 * d1)
      m32 := t3 * d3 * d1
      m33 := d3 * d2 }

/-- The determinant of a block, as a polynomial in its label. -/
def blockDet (l : R × R) : R := (1 + g * l.1 + e * l.1 * l.2) * l.2

theorem prod_forward (u v w : R × R) :
    (forward g e (u, v, w)).m11 * (forward g e (u, v, w)).m22 * (forward g e (u, v, w)).m33 =
      blockDet g e u * blockDet g e v * blockDet g e w := by
  obtain ⟨t1, d1⟩ := u
  obtain ⟨t2, d2⟩ := v
  obtain ⟨t3, d3⟩ := w
  simp only [forward, blockDet]
  ring

theorem prod_reverse (x y z : R × R) :
    (reverse g e (x, y, z)).m11 * (reverse g e (x, y, z)).m22 * (reverse g e (x, y, z)).m33 =
      blockDet g e x * blockDet g e y * blockDet g e z := by
  obtain ⟨t1, d1⟩ := x
  obtain ⟨t2, d2⟩ := y
  obtain ⟨t3, d3⟩ := z
  simp only [reverse, blockDet]
  ring

end Polynomial

variable {K : Type*} [Field K] (g e : K)

/-- The block `[[1 + g t + e t d, 0], [t d, d]]`. -/
def block (l : Label K) : Matrix (Fin 2) (Fin 2) K :=
  !![1 + g * l.1 + e * l.1 * l.2, 0; l.1 * l.2, l.2]

theorem block_det (l : Label K) : (block g e l).det = blockDet g e l := by
  simp [block, Matrix.det_fin_two, blockDet]

theorem block_det_ne_zero {l : Label K} (h : blockDet g e l ≠ 0) : (block g e l).det ≠ 0 := by
  rw [block_det]
  exact h

/-- The explicit rational inverse of `forward g e`. -/
def solve (M : Entries K) : Triple (Label K) :=
  ((M.m21 * M.V g e / (g * M.m22 * M.Y g e), g * M.m22 * M.m33 * M.U e / M.V g e),
    (M.m31 * M.N g e / (g * M.m33 * M.U e), g * M.m33 * M.U e / M.N g e),
    (M.m32 / M.m33, M.N g e / (g * M.U e)))

/-- The explicit rational inverse of `reverse g e`. -/
def solveRev (M : Entries K) : Triple (Label K) :=
  ((M.m21 / M.m22, M.Vr g e / (e * M.m33 * M.Ur g)),
    (M.Kr * M.Ur g / M.Yr g e, M.Nr g e / (e * M.Ur g)),
    (M.m32 * M.Nr g e / M.Vr g e, e * M.m33 * M.Ur g / M.Nr g e))

/-- The explicit rational local map: the output for input `q`. -/
def localMap (q : Triple (Label K)) : Triple (Label K) := solve g e (reverse g e q)

/-- The explicit rational inverse local map: the input for output `q'`. -/
def invMap (q' : Triple (Label K)) : Triple (Label K) := solveRev g e (forward g e q')

/-- The domain of the local map: a principal open subset of `K⁶`. -/
def Domain (q : Triple (Label K)) : Prop := (reverse g e q).guard g e ≠ 0

/-- The domain of the inverse local map: a principal open subset of `K⁶`. -/
def InvDomain (q' : Triple (Label K)) : Prop := (forward g e q').rguard g e ≠ 0

private theorem forward_product (t1 d1 t2 d2 t3 d3 : K) :
    emb12 (block g e (t1, d1)) * emb13 (block g e (t2, d2)) * emb23 (block g e (t3, d3)) =
      !![(1 + g * t1 + e * t1 * d1) * (1 + g * t2 + e * t2 * d2), 0, 0;
        t1 * d1 * (1 + g * t2 + e * t2 * d2), d1 * (1 + g * t3 + e * t3 * d3), 0;
        t2 * d2, d2 * (t3 * d3), d2 * d3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem reverse_product (t1 d1 t2 d2 t3 d3 : K) :
    emb23 (block g e (t3, d3)) * emb13 (block g e (t2, d2)) * emb12 (block g e (t1, d1)) =
      !![(1 + g * t2 + e * t2 * d2) * (1 + g * t1 + e * t1 * d1), 0, 0;
        (1 + g * t3 + e * t3 * d3) * (t1 * d1), (1 + g * t3 + e * t3 * d3) * d1, 0;
        t3 * d3 * (t1 * d1) + d3 * (t2 * d2) * (1 + g * t1 + e * t1 * d1), t3 * d3 * d1,
          d3 * d2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [block, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]; try ring)

/-- The original local equation says that the two triple products have the same six entries in
positions `(1,1), (2,1), (2,2), (3,1), (3,2), (3,3)`; the other three entries vanish on both
sides. -/
theorem localEquation_iff (q q' : Triple (Label K)) :
    LocalEquation (block g e) q q' ↔ forward g e q' = reverse g e q := by
  obtain ⟨⟨t1, d1⟩, ⟨t2, d2⟩, ⟨t3, d3⟩⟩ := q
  obtain ⟨⟨T1, D1⟩, ⟨T2, D2⟩, ⟨T3, D3⟩⟩ := q'
  rw [LocalEquation, forward_product, reverse_product]
  simp only [forward, reverse, Entries.mk.injEq]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using congrArg (fun M ↦ M 0 0) h
    · simpa using congrArg (fun M ↦ M 1 0) h
    · simpa using congrArg (fun M ↦ M 1 1) h
    · simpa using congrArg (fun M ↦ M 2 0) h
    · simpa using congrArg (fun M ↦ M 2 1) h
    · simpa using congrArg (fun M ↦ M 2 2) h
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    rw [h1, h2, h3, h4, h5, h6]

variable {g e}

/-- On the principal open set of the guard, `solve g e` is a right inverse of `forward g e`. -/
theorem forward_solve (hg : g ≠ 0) {M : Entries K} (hM : M.guard g e ≠ 0) :
    forward g e (solve g e M) = M := by
  simp only [Entries.guard, mul_ne_zero_iff] at hM
  obtain ⟨⟨⟨⟨hU, hN⟩, hV⟩, hY⟩, ⟨h11, h22⟩, h33⟩ := hM
  have hU' : M.U e = M.m31 * M.m22 + e * M.m21 * M.m32 := rfl
  have hN' : M.N g e =
      M.m22 * M.m33 * (M.m11 - 1 - e * M.m31 - e * M.m21) - g * M.m21 * (M.m33 + g * M.m32) :=
    rfl
  have hV' : M.V g e = g * M.U e * (M.m33 + g * M.m32) + e * M.m32 * M.N g e := rfl
  have hY' : M.Y g e = M.m33 * M.U e * (1 + e * M.m31) + M.m31 * M.N g e := rfl
  -- the `a`-entries of the three output blocks
  have ha1 : 1 + g * (M.m21 * M.V g e / (g * M.m22 * M.Y g e)) +
      e * (M.m21 * M.V g e / (g * M.m22 * M.Y g e)) * (g * M.m22 * M.m33 * M.U e / M.V g e) =
      M.m11 * M.m33 * M.U e / M.Y g e := by
    field_simp
    rw [hY', hV', hN', hU']
    ring
  have ha2 : 1 + g * (M.m31 * M.N g e / (g * M.m33 * M.U e)) +
      e * (M.m31 * M.N g e / (g * M.m33 * M.U e)) * (g * M.m33 * M.U e / M.N g e) =
      M.Y g e / (M.m33 * M.U e) := by
    rw [hY']
    field_simp
    ring
  have ha3 : 1 + g * (M.m32 / M.m33) + e * (M.m32 / M.m33) * (M.N g e / (g * M.U e)) =
      M.V g e / (g * M.m33 * M.U e) := by
    rw [hV']
    field_simp
  refine Entries.ext ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [solve, forward]
    rw [ha1, ha2]
    field_simp
  · simp only [solve, forward]
    rw [ha2]
    field_simp
  · simp only [solve, forward]
    rw [ha3]
    field_simp
  · simp only [solve, forward]
    field_simp
  · simp only [solve, forward]
    field_simp
  · simp only [solve, forward]
    field_simp

/-- On the principal open set of the guard, `solve g e` is a left inverse of `forward g e`.
The triple `q'` is arbitrary: no invertibility of its blocks is assumed. -/
theorem solve_forward (hg : g ≠ 0) (q' : Triple (Label K))
    (h : (forward g e q').guard g e ≠ 0) : solve g e (forward g e q') = q' := by
  obtain ⟨⟨t1, d1⟩, ⟨t2, d2⟩, ⟨t3, d3⟩⟩ := q'
  generalize hM : forward g e ((t1, d1), (t2, d2), (t3, d3)) = M at h
  set a2 := 1 + g * t2 + e * t2 * d2
  set a3 := 1 + g * t3 + e * t3 * d3
  set Φ := t2 + g * t2 * t3 + e * d3 * t1 * t3 + e * d3 * t2 * t3 + e * g * d3 * t1 * t2 * t3 +
    e ^ 2 * d2 * d3 * t1 * t2 * t3
  have e21 : M.m21 = t1 * d1 * a2 := by rw [← hM]; rfl
  have e22 : M.m22 = d1 * a3 := by rw [← hM]; rfl
  have e31 : M.m31 = t2 * d2 := by rw [← hM]; rfl
  have e32 : M.m32 = d2 * (t3 * d3) := by rw [← hM]; rfl
  have e33 : M.m33 = d2 * d3 := by rw [← hM]; rfl
  have eU : M.U e = d1 * d2 * Φ := by
    rw [← hM]
    simp only [Entries.U, forward, Φ]
    ring
  have eN : M.N g e = g * d1 * d2 * d3 * Φ := by
    rw [← hM]
    simp only [Entries.N, forward, Φ]
    ring
  have eV : M.V g e = g * d1 * d2 ^ 2 * d3 * a3 * Φ := by
    rw [Entries.V, eU, eN, e32, e33]
    simp only [a3]
    ring
  have eY : M.Y g e = d1 * d2 ^ 2 * d3 * a2 * Φ := by
    rw [Entries.Y, eU, eN, e31, e33]
    simp only [a2]
    ring
  simp only [Entries.guard, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨hU, hN⟩, hV⟩, hY⟩, ⟨-, h22⟩, h33⟩ := h
  simp only [solve, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero hg h22) hY)).mpr ?_
    rw [e21, eV, e22, eY]
    ring
  · refine (div_eq_iff hV).mpr ?_
    rw [e22, e33, eU, eV]
    ring
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero hg h33) hU)).mpr ?_
    rw [e31, eN, e33, eU]
    ring
  · refine (div_eq_iff hN).mpr ?_
    rw [e33, eU, eN]
    ring
  · refine (div_eq_iff h33).mpr ?_
    rw [e32, e33]
    ring
  · refine (div_eq_iff (mul_ne_zero hg hU)).mpr ?_
    rw [eN, eU]
    ring

/-- On the principal open set of `rguard`, `solveRev g e` is a right inverse of
`reverse g e`. -/
theorem reverse_solveRev (he : e ≠ 0) {M : Entries K} (hM : M.rguard g e ≠ 0) :
    reverse g e (solveRev g e M) = M := by
  simp only [Entries.rguard, mul_ne_zero_iff] at hM
  obtain ⟨⟨⟨⟨hU, hN⟩, hV⟩, hY⟩, ⟨h11, h22⟩, h33⟩ := hM
  have hK' : M.Kr = M.m31 * M.m22 - M.m21 * M.m32 := rfl
  have hU' : M.Ur g = M.Kr - g * M.m21 * M.m32 := rfl
  have hN' : M.Nr g e = M.m22 * M.m33 * (M.m11 - 1) - g * M.Kr - g * M.m21 * M.m33 -
      e * M.m21 * M.m33 * (M.m22 - e * M.m32) := rfl
  have hV' : M.Vr g e = e * M.Ur g * M.m33 * (M.m22 - e * M.m32) - g * M.m32 * M.Nr g e := rfl
  have hY' : M.Yr g e = M.m33 * M.Ur g * (M.m22 + g * M.m21) + M.m21 * M.Vr g e := rfl
  -- the `a`-entries of the three input blocks
  have ha1 : 1 + g * (M.m21 / M.m22) + e * (M.m21 / M.m22) * (M.Vr g e / (e * M.m33 * M.Ur g)) =
      M.Yr g e / (M.m22 * M.m33 * M.Ur g) := by
    rw [hY']
    field_simp
  have ha2 : 1 + g * (M.Kr * M.Ur g / M.Yr g e) +
      e * (M.Kr * M.Ur g / M.Yr g e) * (M.Nr g e / (e * M.Ur g)) =
      M.m11 * M.m22 * M.m33 * M.Ur g / M.Yr g e := by
    field_simp
    rw [hY', hV', hN', hU', hK']
    ring
  have ha3 : 1 + g * (M.m32 * M.Nr g e / M.Vr g e) +
      e * (M.m32 * M.Nr g e / M.Vr g e) * (e * M.m33 * M.Ur g / M.Nr g e) =
      e * M.m22 * M.m33 * M.Ur g / M.Vr g e := by
    field_simp
    rw [hV']
    ring
  refine Entries.ext ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [solveRev, reverse]
    rw [ha1, ha2]
    field_simp
  · simp only [solveRev, reverse]
    rw [ha3]
    field_simp
  · simp only [solveRev, reverse]
    rw [ha3]
    field_simp
  · simp only [solveRev, reverse]
    rw [ha1]
    field_simp
    rw [hK']
    ring
  · simp only [solveRev, reverse]
    field_simp
  · simp only [solveRev, reverse]
    field_simp

/-- On the principal open set of `rguard`, `solveRev g e` is a left inverse of
`reverse g e`. -/
theorem solveRev_reverse (he : e ≠ 0) (q : Triple (Label K))
    (h : (reverse g e q).rguard g e ≠ 0) : solveRev g e (reverse g e q) = q := by
  obtain ⟨⟨t1, d1⟩, ⟨t2, d2⟩, ⟨t3, d3⟩⟩ := q
  generalize hM : reverse g e ((t1, d1), (t2, d2), (t3, d3)) = M at h
  set a1 := 1 + g * t1 + e * t1 * d1
  set a3 := 1 + g * t3 + e * t3 * d3
  set Ψ := d2 * t2 + g * d2 * t1 * t2 - g * d1 * t1 * t3 + e * d1 * d2 * t1 * t2
  have e21 : M.m21 = a3 * (t1 * d1) := by rw [← hM]; rfl
  have e22 : M.m22 = a3 * d1 := by rw [← hM]; rfl
  have e32 : M.m32 = t3 * d3 * d1 := by rw [← hM]; rfl
  have e33 : M.m33 = d3 * d2 := by rw [← hM]; rfl
  have eK : M.Kr = d1 * d2 * d3 * t2 * a1 * a3 := by
    rw [← hM]
    simp only [Entries.Kr, reverse, a1, a3]
    ring
  have eU : M.Ur g = d1 * d3 * a3 * Ψ := by
    rw [Entries.Ur, eK, e21, e32]
    simp only [a1, Ψ]
    ring
  have eN : M.Nr g e = e * d1 * d2 * d3 * a3 * Ψ := by
    rw [← hM]
    simp only [Entries.Nr, Entries.Kr, reverse, a3, Ψ]
    ring
  have eV : M.Vr g e = e * d1 ^ 2 * d2 * d3 ^ 2 * a3 * Ψ := by
    rw [Entries.Vr, eU, eN, e22, e32, e33]
    simp only [a3]
    ring
  have eY : M.Yr g e = d1 ^ 2 * d2 * d3 ^ 2 * a1 * a3 ^ 2 * Ψ := by
    rw [Entries.Yr, eU, eV, e21, e22, e33]
    simp only [a1]
    ring
  simp only [Entries.rguard, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨hU, hN⟩, hV⟩, hY⟩, ⟨-, h22⟩, h33⟩ := h
  simp only [solveRev, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (div_eq_iff h22).mpr ?_
    rw [e21, e22]
    ring
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero he h33) hU)).mpr ?_
    rw [eV, e33, eU]
    ring
  · refine (div_eq_iff hY).mpr ?_
    rw [eK, eU, eY]
    ring
  · refine (div_eq_iff (mul_ne_zero he hU)).mpr ?_
    rw [eN, eU]
    ring
  · refine (div_eq_iff hV).mpr ?_
    rw [e32, eN, eV]
    ring
  · refine (div_eq_iff hN).mpr ?_
    rw [e33, eU, eN]
    ring

/-- Generic local uniqueness of the output, pointwise form: for every input in the domain, the
original local equation holds exactly for the explicit output, among all candidate outputs. -/
theorem local_iff (hg : g ≠ 0) (q : Triple (Label K)) (hq : Domain g e q)
    (q' : Triple (Label K)) : LocalEquation (block g e) q q' ↔ q' = localMap g e q := by
  rw [localEquation_iff]
  constructor
  · intro h
    rw [localMap, ← h]
    exact (solve_forward hg q' (h ▸ hq)).symm
  · rintro rfl
    exact forward_solve hg hq

/-- Generic local uniqueness of the input, pointwise form. -/
theorem inverse_local_iff (he : e ≠ 0) (q' : Triple (Label K)) (hq' : InvDomain g e q')
    (q : Triple (Label K)) : LocalEquation (block g e) q q' ↔ q = invMap g e q' := by
  rw [localEquation_iff]
  constructor
  · intro h
    rw [invMap, h]
    exact (solveRev_reverse he q (h ▸ hq')).symm
  · rintro rfl
    exact (reverse_solveRev he hq').symm

/-- All three input blocks are invertible on the domain. -/
theorem det_ne_zero_of_domain (q : Triple (Label K)) (hq : Domain g e q) :
    (block g e q.1).det ≠ 0 ∧ (block g e q.2.1).det ≠ 0 ∧ (block g e q.2.2).det ≠ 0 := by
  obtain ⟨x, y, z⟩ := q
  have h := right_ne_zero_of_mul hq
  rw [prod_reverse] at h
  exact ⟨block_det_ne_zero g e (left_ne_zero_of_mul (left_ne_zero_of_mul h)),
    block_det_ne_zero g e (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    block_det_ne_zero g e (right_ne_zero_of_mul h)⟩

/-- All three output blocks are invertible on the domain. -/
theorem localMap_det_ne_zero (hg : g ≠ 0) (q : Triple (Label K)) (hq : Domain g e q) :
    (block g e (localMap g e q).1).det ≠ 0 ∧ (block g e (localMap g e q).2.1).det ≠ 0 ∧
      (block g e (localMap g e q).2.2).det ≠ 0 := by
  have h := right_ne_zero_of_mul hq
  have hf : forward g e (localMap g e q) = reverse g e q := forward_solve hg hq
  rw [← hf] at h
  generalize localMap g e q = t at h ⊢
  obtain ⟨u, v, w⟩ := t
  rw [prod_forward] at h
  exact ⟨block_det_ne_zero g e (left_ne_zero_of_mul (left_ne_zero_of_mul h)),
    block_det_ne_zero g e (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    block_det_ne_zero g e (right_ne_zero_of_mul h)⟩

/-- All three output blocks are invertible on the inverse domain. -/
theorem det_ne_zero_of_invDomain (q' : Triple (Label K)) (hq' : InvDomain g e q') :
    (block g e q'.1).det ≠ 0 ∧ (block g e q'.2.1).det ≠ 0 ∧ (block g e q'.2.2).det ≠ 0 := by
  obtain ⟨u, v, w⟩ := q'
  have h := right_ne_zero_of_mul hq'
  rw [prod_forward] at h
  exact ⟨block_det_ne_zero g e (left_ne_zero_of_mul (left_ne_zero_of_mul h)),
    block_det_ne_zero g e (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    block_det_ne_zero g e (right_ne_zero_of_mul h)⟩

/-- All three input blocks are invertible on the inverse domain. -/
theorem invMap_det_ne_zero (he : e ≠ 0) (q' : Triple (Label K)) (hq' : InvDomain g e q') :
    (block g e (invMap g e q').1).det ≠ 0 ∧ (block g e (invMap g e q').2.1).det ≠ 0 ∧
      (block g e (invMap g e q').2.2).det ≠ 0 := by
  have h := right_ne_zero_of_mul hq'
  have hf : reverse g e (invMap g e q') = forward g e q' := reverse_solveRev he hq'
  rw [← hf] at h
  generalize invMap g e q' = t at h ⊢
  obtain ⟨x, y, z⟩ := t
  rw [prod_reverse] at h
  exact ⟨block_det_ne_zero g e (left_ne_zero_of_mul (left_ne_zero_of_mul h)),
    block_det_ne_zero g e (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    block_det_ne_zero g e (right_ne_zero_of_mul h)⟩

end IntegrableSystems.Simplex.GaugeClass8.BQ
