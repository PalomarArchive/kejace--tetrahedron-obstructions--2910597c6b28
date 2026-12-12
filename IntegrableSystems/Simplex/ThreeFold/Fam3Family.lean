module

public import IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
public import Mathlib.Tactic

/-!
# Family 3 (the 3-fold cylinder over `bQ` / `X_g`): `a d = d + g c + e c d` (`b` free)

In the polynomial chart on `𝔸³` with coordinates `(t, b, d)` (where `c = t d`), the shared block is

    A_{g,e}(t, b, d) = [[1 + g t + e t d, b], [t d, d]].

Restricting to `{b = 0}` gives the hyperplane family `bQ` (`GaugeClass8.BQ`), and on the curve
`e = -1 - g` it gives the non-rigid tetrahedron surface `X_g` (`GaugeClass7.Tri`). Freeing `b`
produces a birational 3-fold in Class `B₁` (its Newton polytope projects under
`π_b(i, j, k, l) = (i + j, k - j, l + j)` onto `B₁`), whose determinant is
`d (1 + g t + e t d - b t)`.

Main results, for every field `K` and every `g ≠ 0`, `e ≠ 0`:

* `localEquation_iff`: the local equation says `forward g e q' = reverse g e q`.
* `forward_solve`, `solve_forward`: on the principal open set `guard g e ≠ 0`, `forward` and
  `solve` are mutually inverse.
* `reverse_solveRev`, `solveRev_reverse`: on the principal open set `rguard g e ≠ 0`, `reverse`
  and `solveRev` are mutually inverse (via the `B₂` linear system on `Mᵀ`).
* `local_iff`, `inverse_local_iff`: pointwise two-sided local uniqueness on explicit domains.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.Fam3

open Matrix
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge

/-- A label `(t, b, d)` in the polynomial chart of `a d = d + g c + e c d` (`b` free). -/
abbrev Label (K : Type*) := K × K × K

/-- The nine entries of a `3 × 3` matrix. -/
@[ext]
structure Entries (K : Type*) where
  m11 : K
  m12 : K
  m13 : K
  m21 : K
  m22 : K
  m23 : K
  m31 : K
  m32 : K
  m33 : K

section Polynomial

variable {R : Type*} [CommRing R]

namespace Entries

def tr (M : Entries R) : Entries R :=
  ⟨M.m11, M.m21, M.m31, M.m12, M.m22, M.m32, M.m13, M.m23, M.m33⟩

def N (M : Entries R) : R := M.m12 * M.m33 - M.m13 * M.m32
def Δ (M : Entries R) : R := M.m22 * M.m33 - M.m23 * M.m32
def E (M : Entries R) : R := M.m11 * M.Δ - M.m21 * M.N
def Km (M : Entries R) : R := M.m11 * M.m22 - M.m12 * M.m21
def T (M : Entries R) : R := M.m11 * M.m23 - M.m13 * M.m21
def P (M : Entries R) : R := M.m12 * M.m23 - M.m13 * M.m22

def det (M : Entries R) : R :=
  M.m11 * (M.m22 * M.m33 - M.m23 * M.m32) - M.m12 * (M.m21 * M.m33 - M.m23 * M.m31) +
    M.m13 * (M.m21 * M.m32 - M.m22 * M.m31)

theorem det_tr (M : Entries R) : M.tr.det = M.det := by
  simp only [det, tr]; ring

/-! Forward (`B₁`) linear-system quantities. -/
def Au (e : R) (M : Entries R) : R := M.m11 - e * M.m21
def Bv (e : R) (M : Entries R) : R := 1 + e * M.m31
def Cw (g : R) (M : Entries R) : R := M.m33 + g * M.m32
def H (e : R) (M : Entries R) : R := M.m31 * M.Km * M.Δ + e * M.m21 * M.m32 * M.E
def N1 (g e : R) (M : Entries R) : R :=
  M.Au e * M.m31 * M.m33 * M.Km * M.Δ +
    M.m21 * M.E * (M.Bv e * e * M.m32 * M.m33 - g * M.m31 * M.Cw g)
def N2 (g e : R) (M : Entries R) : R :=
  g * M.m31 * M.Cw g + e * M.m32 * M.m33 * (M.Au e - M.Bv e)
def N3 (g e : R) (M : Entries R) : R :=
  M.m33 * M.Km * M.Δ * (M.Au e - M.Bv e) - g * M.m21 * M.E * M.Cw g

/-- Guard polynomial for `solve g e`. -/
def guard (g e : R) (M : Entries R) : R :=
  M.m33 * M.Δ * M.E * M.Km * M.H e * M.N1 g e * M.N2 g e * M.N3 g e * M.det

/-! Reverse (`B₂` on `Mᵀ`) linear-system quantities. -/
def Du (g : R) (M : Entries R) : R := M.Δ + g * M.N
def Ev (g : R) (M : Entries R) : R := M.E + g * M.P
def Fw (e : R) (M : Entries R) : R := M.Km - e * M.T
def HR (g : R) (M : Entries R) : R := M.m11 * M.m33 * M.P + g * M.N * M.T
def R1 (g e : R) (M : Entries R) : R :=
  M.m33 * M.E * M.P * M.Du g + M.N * M.Δ * (g * M.T * M.Ev g + e * M.m33 * M.P * M.Fw e)
def R2 (g e : R) (M : Entries R) : R :=
  g * M.T * M.E * M.Du g - M.m11 * M.Δ * (g * M.T * M.Ev g + e * M.m33 * M.P * M.Fw e)
def R3 (g e : R) (M : Entries R) : R :=
  M.m11 * M.Δ * M.Ev g - e * M.N * M.Δ * M.Fw e - M.E * M.Du g

/-- Guard polynomial for `solveRev g e` (evaluated on `M.tr`). -/
def rguardAux (g e : R) (M : Entries R) : R :=
  M.m33 * M.Δ * M.E * M.Km * M.HR g * M.R1 g e * M.R2 g e * M.R3 g e * M.det

def rguard (g e : R) (M : Entries R) : R := M.tr.rguardAux g e

end Entries

/-- The `(0,0)` entry `1 + g t + e t d` of a block. -/
def alpha (g e : R) (l : Label R) : R := 1 + g * l.1 + e * l.1 * l.2.2

/-- The determinant of a block, as a polynomial in its label. -/
def blockDet (g e : R) (l : Label R) : R :=
  alpha g e l * l.2.2 - l.2.1 * (l.1 * l.2.2)

/-- The entries of `A₁₂(u) A₁₃(v) A₂₃(w)`. -/
def forward (g e : R) : Triple (Label R) → Entries R
  | (u, v, w) =>
    let a1 := alpha g e u; let b1 := u.2.1; let c1 := u.1 * u.2.2; let d1 := u.2.2
    let a2 := alpha g e v; let b2 := v.2.1; let c2 := v.1 * v.2.2; let d2 := v.2.2
    let a3 := alpha g e w; let b3 := w.2.1; let c3 := w.1 * w.2.2; let d3 := w.2.2
    { m11 := a1 * a2
      m12 := b1 * a3 + a1 * b2 * c3
      m13 := b1 * b3 + a1 * b2 * d3
      m21 := c1 * a2
      m22 := d1 * a3 + c1 * b2 * c3
      m23 := d1 * b3 + c1 * b2 * d3
      m31 := c2
      m32 := d2 * c3
      m33 := d2 * d3 }

/-- The entries of `A₂₃(z) A₁₃(y) A₁₂(x)`. -/
def reverse (g e : R) : Triple (Label R) → Entries R
  | (x, y, z) =>
    let a1 := alpha g e x; let b1 := x.2.1; let c1 := x.1 * x.2.2; let d1 := x.2.2
    let a2 := alpha g e y; let b2 := y.2.1; let c2 := y.1 * y.2.2; let d2 := y.2.2
    let a3 := alpha g e z; let b3 := z.2.1; let c3 := z.1 * z.2.2; let d3 := z.2.2
    { m11 := a2 * a1
      m12 := a2 * b1
      m13 := b2
      m21 := b3 * c2 * a1 + a3 * c1
      m22 := b3 * c2 * b1 + a3 * d1
      m23 := b3 * d2
      m31 := d3 * c2 * a1 + c3 * c1
      m32 := d3 * c2 * b1 + c3 * d1
      m33 := d3 * d2 }

theorem det_forward (g e : R) (u v w : Label R) :
    (forward g e (u, v, w)).det = blockDet g e u * blockDet g e v * blockDet g e w := by
  simp only [forward, Entries.det, blockDet]; ring

theorem det_reverse (g e : R) (x y z : Label R) :
    (reverse g e (x, y, z)).det = blockDet g e x * blockDet g e y * blockDet g e z := by
  simp only [reverse, Entries.det, blockDet]; ring

end Polynomial

variable {K : Type*} [Field K]

/-- The block `[[1 + g t + e t d, b], [t d, d]]`. -/
def block (g e : K) (l : Label K) : Matrix (Fin 2) (Fin 2) K :=
  !![alpha g e l, l.2.1; l.1 * l.2.2, l.2.2]

theorem block_det (g e : K) (l : Label K) : (block g e l).det = blockDet g e l := by
  simp [block, Matrix.det_fin_two, blockDet]

/-- The explicit rational inverse of `forward g e`. -/
def solve (g e : K) (M : Entries K) : Triple (Label K) :=
  ((M.m21 * M.E * M.N2 g e / (g * M.N1 g e),
    g * M.m33 * M.H e * M.N / (M.E * M.Δ * M.N2 g e),
    g * M.m33 * M.H e / (M.E * M.N2 g e)),
   (M.m31 * M.N3 g e / (g * M.m33 * M.H e),
    -(g * M.P * M.N1 g e) / (M.E * M.N3 g e),
    g * M.m33 * M.H e / M.N3 g e),
   (M.m32 / M.m33,
    M.Δ * M.T * M.N2 g e / (g * M.m33 * M.H e),
    M.N3 g e / (g * M.H e)))

/-- The explicit rational inverse of `reverse g e` (evaluated via `M.tr`). -/
def solveRevAux (g e : K) (M : Entries K) : Triple (Label K) :=
  ((M.N / M.Δ,
    M.m21 * M.R1 g e / (M.E * M.Δ * M.HR g),
    -M.R2 g e / (e * M.E * M.HR g)),
   (-(M.P * M.Δ * M.HR g) / M.R1 g e,
    M.m31,
    -(M.m33 * M.R3 g e) / (e * M.Δ * M.HR g)),
   (M.T * M.R3 g e / M.R2 g e,
    -(e * M.m32 * M.Δ * M.HR g) / (M.m33 * M.R3 g e),
    -(e * M.Δ * M.HR g) / M.R3 g e))

def solveRev (g e : K) (M : Entries K) : Triple (Label K) := solveRevAux g e M.tr

def localMap (g e : K) (q : Triple (Label K)) : Triple (Label K) := solve g e (reverse g e q)
def invMap (g e : K) (q' : Triple (Label K)) : Triple (Label K) := solveRev g e (forward g e q')
def Domain (g e : K) (q : Triple (Label K)) : Prop := (reverse g e q).guard g e ≠ 0
def InvDomain (g e : K) (q' : Triple (Label K)) : Prop := (forward g e q').rguard g e ≠ 0

private theorem forward_product (g e : K) (u v w : Label K) :
    emb12 (block g e u) * emb13 (block g e v) * emb23 (block g e w) =
      let M := forward g e (u, v, w)
      !![M.m11, M.m12, M.m13; M.m21, M.m22, M.m23; M.m31, M.m32, M.m33] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, forward, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem reverse_product (g e : K) (x y z : Label K) :
    emb23 (block g e z) * emb13 (block g e y) * emb12 (block g e x) =
      let M := reverse g e (x, y, z)
      !![M.m11, M.m12, M.m13; M.m21, M.m22, M.m23; M.m31, M.m32, M.m33] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, reverse, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]

theorem localEquation_iff (g e : K) (q q' : Triple (Label K)) :
    LocalEquation (block g e) q q' ↔ forward g e q' = reverse g e q := by
  obtain ⟨x, y, z⟩ := q
  obtain ⟨u, v, w⟩ := q'
  rw [LocalEquation, forward_product, reverse_product]
  constructor
  · intro h
    refine Entries.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simpa using congrArg (fun M ↦ M 0 0) h
    · simpa using congrArg (fun M ↦ M 0 1) h
    · simpa using congrArg (fun M ↦ M 0 2) h
    · simpa using congrArg (fun M ↦ M 1 0) h
    · simpa using congrArg (fun M ↦ M 1 1) h
    · simpa using congrArg (fun M ↦ M 1 2) h
    · simpa using congrArg (fun M ↦ M 2 0) h
    · simpa using congrArg (fun M ↦ M 2 1) h
    · simpa using congrArg (fun M ↦ M 2 2) h
  · intro h
    rw [h]

/-- Minor-based base factorization recovers any `3 × 3` matrix with `E, Km ≠ 0`. -/
private theorem base_factor_eq (M : Entries K) (hE : M.E ≠ 0) (hK : M.Km ≠ 0)
    (e1 e2 f : K) (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) (hf : f ≠ 0) :
    let u0 : Matrix (Fin 2) (Fin 2) K := !![e1 * M.m11, e2 * (M.Km * M.N / M.E);
      e1 * M.m21, e2 * (M.Km * M.Δ / M.E)]
    let v0 : Matrix (Fin 2) (Fin 2) K := !![e1⁻¹, f * (-M.P / M.E) / e1; M.m31, f]
    let w0 : Matrix (Fin 2) (Fin 2) K := !![e2⁻¹, M.T / M.Km / e2; M.m32 / f, M.m33 / f]
    emb12 u0 * emb13 v0 * emb23 w0 =
      !![M.m11, M.m12, M.m13; M.m21, M.m22, M.m23; M.m31, M.m32, M.m33] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]
  · field_simp
  · field_simp; simp only [Entries.E, Entries.Km, Entries.N, Entries.Δ, Entries.P]; ring
  · field_simp; simp only [Entries.E, Entries.N, Entries.Δ, Entries.P, Entries.T]; ring
  · field_simp
  · field_simp; simp only [Entries.E, Entries.Km, Entries.N, Entries.Δ, Entries.P]; ring
  · field_simp; simp only [Entries.E, Entries.N, Entries.Δ, Entries.P, Entries.T]; ring
  · field_simp
  · field_simp

private theorem emb_transpose_fwd_rev (M₁ M₂ M₃ : Matrix (Fin 2) (Fin 2) K) :
    (emb12 M₁ * emb13 M₂ * emb23 M₃)ᵀ = emb23 M₃ᵀ * emb13 M₂ᵀ * emb12 M₁ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- On the principal open set of `guard`, `solve g e` is a right inverse of `forward g e`. -/
theorem forward_solve {g e : K} (hg : g ≠ 0) {M : Entries K} (hM : M.guard g e ≠ 0) :
    forward g e (solve g e M) = M := by
  simp only [Entries.guard, mul_ne_zero_iff] at hM
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h33, hΔ⟩, hE⟩, hK⟩, hH⟩, hN1⟩, hN2⟩, hN3⟩, -⟩ := hM
  set e1 : K := M.m33 * M.H e / M.N1 g e with he1_def
  set e2 : K := g * M.m33 * M.H e / (M.Km * M.Δ * M.N2 g e) with he2_def
  set f  : K := g * M.m33 * M.H e / M.N3 g e with hf_def
  have he1 : e1 ≠ 0 := div_ne_zero (mul_ne_zero h33 hH) hN1
  have he2 : e2 ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hg h33) hH)
    (mul_ne_zero (mul_ne_zero hK hΔ) hN2)
  have hf : f ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hg h33) hH) hN3
  have hN1_eq : M.N1 g e + M.m21 * M.E * M.N2 g e + e * M.m21 * M.m33 * M.H e =
      M.m11 * M.m33 * M.H e := by
    simp only [Entries.N1, Entries.N2, Entries.H, Entries.Au, Entries.Bv, Entries.Cw]; ring
  have hV_eq : M.m33 * M.H e + M.m31 * M.N3 g e + e * M.m31 * M.m33 * M.H e = M.N1 g e := by
    simp only [Entries.N1, Entries.N3, Entries.H, Entries.Au, Entries.Bv, Entries.Cw]; ring
  have hW_eq : g * M.m33 * M.H e + g * M.m32 * g * M.H e + e * M.m32 * M.N3 g e =
      M.Km * M.Δ * M.N2 g e := by
    simp only [Entries.N2, Entries.N3, Entries.H, Entries.Au, Entries.Bv, Entries.Cw]; ring
  have hu : block g e (solve g e M).1 =
      !![e1 * M.m11, e2 * (M.Km * M.N / M.E); e1 * M.m21, e2 * (M.Km * M.Δ / M.E)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block, solve, alpha, he1_def, he2_def]
    · field_simp; linear_combination hN1_eq
    · field_simp
    · field_simp
    · field_simp
  have hv : block g e (solve g e M).2.1 =
      !![e1⁻¹, f * (-M.P / M.E) / e1; M.m31, f] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block, solve, alpha, he1_def, hf_def]
    · field_simp; linear_combination hV_eq
    · field_simp
    · field_simp
  have hw : block g e (solve g e M).2.2 =
      !![e2⁻¹, M.T / M.Km / e2; M.m32 / f, M.m33 / f] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block, solve, alpha, he2_def, hf_def]
    · field_simp; linear_combination hW_eq
    · field_simp
    · field_simp
    · field_simp
  have hprod := base_factor_eq M hE hK e1 e2 f he1 he2 hf
  dsimp only at hprod
  rw [← hu, ← hv, ← hw, forward_product] at hprod
  refine Entries.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa using congrFun (congrFun hprod 0) 0
  · simpa using congrFun (congrFun hprod 0) 1
  · simpa using congrFun (congrFun hprod 0) 2
  · simpa using congrFun (congrFun hprod 1) 0
  · simpa using congrFun (congrFun hprod 1) 1
  · simpa using congrFun (congrFun hprod 1) 2
  · simpa using congrFun (congrFun hprod 2) 0
  · simpa using congrFun (congrFun hprod 2) 1
  · simpa using congrFun (congrFun hprod 2) 2

/-- On the principal open set of `guard`, `solve g e` is a left inverse of `forward g e`. -/
theorem solve_forward {g e : K} (hg : g ≠ 0) (q' : Triple (Label K))
    (h : (forward g e q').guard g e ≠ 0) :
    solve g e (forward g e q') = q' := by
  obtain ⟨⟨t1, b1, d1⟩, ⟨t2, b2, d2⟩, ⟨t3, b3, d3⟩⟩ := q'
  generalize hM : forward g e ((t1, b1, d1), (t2, b2, d2), (t3, b3, d3)) = M at h ⊢
  set a1 := 1 + g * t1 + e * t1 * d1 with ha1
  set a2 := 1 + g * t2 + e * t2 * d2 with ha2
  set a3 := 1 + g * t3 + e * t3 * d3 with ha3
  set dt1 := a1 - b1 * t1 with hdt1
  set dt3 := a3 - b3 * t3 with hdt3
  set W := t2 * d2 * e * t3 * d3 * e * t1 + t2 * g * t3 * d3 * e * t1 + t1 * t3 * d3 * e +
    t2 * t3 * d3 * e + t2 * g * t3 + t2 with hW
  have e11 : M.m11 = a1 * a2 := by rw [← hM]; rfl
  have e12 : M.m12 = b1 * a3 + a1 * b2 * (t3 * d3) := by rw [← hM]; rfl
  have e13 : M.m13 = b1 * b3 + a1 * b2 * d3 := by rw [← hM]; rfl
  have e21 : M.m21 = t1 * d1 * a2 := by rw [← hM]; rfl
  have e22 : M.m22 = d1 * a3 + t1 * d1 * b2 * (t3 * d3) := by rw [← hM]; rfl
  have e23 : M.m23 = d1 * b3 + t1 * d1 * b2 * d3 := by rw [← hM]; rfl
  have e31 : M.m31 = t2 * d2 := by rw [← hM]; rfl
  have e32 : M.m32 = d2 * (t3 * d3) := by rw [← hM]; rfl
  have e33 : M.m33 = d2 * d3 := by rw [← hM]; rfl
  clear_value a1 a2 a3 dt1 dt3 W
  have eN : M.N = b1 * d2 * d3 * dt3 := by
    rw [Entries.N, e12, e33, e13, e32, hdt3]; ring
  have eΔ : M.Δ = d1 * d2 * d3 * dt3 := by
    rw [Entries.Δ, e22, e33, e23, e32, hdt3]; ring
  have eE : M.E = d1 * d2 * d3 * a2 * dt1 * dt3 := by
    rw [Entries.E, e11, eΔ, e21, eN, hdt1]; ring
  have eK : M.Km = d1 * a2 * a3 * dt1 := by
    rw [Entries.Km, e11, e22, e12, e21, hdt1]; ring
  have eT : M.T = d1 * b3 * a2 * dt1 := by
    rw [Entries.T, e11, e23, e13, e21, hdt1]; ring
  have eP : M.P = -(d1 * b2 * d3 * dt1 * dt3) := by
    rw [Entries.P, e12, e23, e13, e22, hdt1, hdt3]; ring
  have eH : M.H e = d1 ^ 2 * d2 ^ 2 * d3 * a2 * dt1 * dt3 * W := by
    rw [Entries.H, e31, eK, eΔ, e21, e32, eE, ha2, ha3, hW]; ring
  have eN1 : M.N1 g e = d1 ^ 2 * d2 ^ 3 * d3 ^ 2 * a2 ^ 2 * dt1 * dt3 * W := by
    rw [Entries.N1, Entries.Au, Entries.Bv, Entries.Cw, e11, e21, e31, e32, e33, eK, eΔ, eE,
      ha1, ha2, ha3, hW]; ring
  have eN2 : M.N2 g e = g * d2 ^ 2 * d3 * W := by
    rw [Entries.N2, Entries.Au, Entries.Bv, Entries.Cw, e11, e21, e31, e32, e33,
      ha1, ha2, hW]; ring
  have eN3 : M.N3 g e = g * d1 ^ 2 * d2 ^ 2 * d3 ^ 2 * a2 * dt1 * dt3 * W := by
    rw [Entries.N3, Entries.Au, Entries.Bv, Entries.Cw, e11, e21, e31, e32, e33, eK, eΔ, eE,
      ha1, ha2, ha3, hW]; ring
  simp only [Entries.guard, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h33, hΔ⟩, hE⟩, -⟩, hH⟩, hN1⟩, hN2⟩, hN3⟩, -⟩ := h
  simp only [solve, Prod.mk.injEq]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine (div_eq_iff (mul_ne_zero hg hN1)).mpr ?_; rw [e21, eE, eN2, eN1]; ring
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero hE hΔ) hN2)).mpr ?_
    rw [e33, eH, eN, eE, eΔ, eN2]; ring
  · refine (div_eq_iff (mul_ne_zero hE hN2)).mpr ?_; rw [e33, eH, eE, eN2]; ring
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero hg h33) hH)).mpr ?_
    rw [e31, eN3, e33, eH]; ring
  · refine (div_eq_iff (mul_ne_zero hE hN3)).mpr ?_; rw [eP, eN1, eE, eN3]; ring
  · refine (div_eq_iff hN3).mpr ?_; rw [e33, eH, eN3]; ring
  · refine (div_eq_iff h33).mpr ?_; rw [e32, e33]; ring
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero hg h33) hH)).mpr ?_
    rw [eΔ, eT, eN2, e33, eH]; ring
  · refine (div_eq_iff (mul_ne_zero hg hH)).mpr ?_; rw [eN3, eH]; ring

/-- On the principal open set of `rguard`, `solveRev g e` is a right inverse of `reverse g e`. -/
theorem reverse_solveRev {g e : K} (he : e ≠ 0) {M : Entries K} (hM : M.rguard g e ≠ 0) :
    reverse g e (solveRev g e M) = M := by
  unfold solveRev
  unfold Entries.rguard at hM
  set MT := M.tr with hMT_def
  simp only [Entries.rguardAux, mul_ne_zero_iff] at hM
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h33, hΔ⟩, hE⟩, hK⟩, hHR⟩, hR1⟩, hR2⟩, hR3⟩, -⟩ := hM
  set e1 : K := MT.R1 g e / (MT.E * MT.Δ * MT.HR g) with he1_def
  set e2 : K := -MT.R2 g e / (e * MT.Km * MT.Δ * MT.HR g) with he2_def
  set f  : K := -(MT.m33 * MT.R3 g e) / (e * MT.Δ * MT.HR g) with hf_def
  have he1 : e1 ≠ 0 := div_ne_zero hR1 (mul_ne_zero (mul_ne_zero hE hΔ) hHR)
  have he2 : e2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hR2)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero he hK) hΔ) hHR)
  have hf : f ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero h33 hR3))
    (mul_ne_zero (mul_ne_zero he hΔ) hHR)
  have hU_eq : MT.E * MT.Δ * MT.HR g + g * MT.N * MT.E * MT.HR g - MT.N * MT.R2 g e =
      MT.m11 * MT.R1 g e := by
    simp only [Entries.R1, Entries.R2, Entries.HR, Entries.Du, Entries.Ev, Entries.Fw]; ring
  have hV_eq : MT.R1 g e - g * MT.P * MT.Δ * MT.HR g + MT.P * MT.m33 * MT.R3 g e =
      MT.E * MT.Δ * MT.HR g := by
    simp only [Entries.R1, Entries.R3, Entries.HR, Entries.Du, Entries.Ev, Entries.Fw]; ring
  have hW_eq : MT.R2 g e + g * MT.T * MT.R3 g e - e ^ 2 * MT.T * MT.Δ * MT.HR g =
      -(e * MT.Km * MT.Δ * MT.HR g) := by
    simp only [Entries.R2, Entries.R3, Entries.HR, Entries.Du, Entries.Ev, Entries.Fw]; ring
  have hu : (block g e (solveRevAux g e MT).1)ᵀ =
      !![e1 * MT.m11, e2 * (MT.Km * MT.N / MT.E); e1 * MT.m21, e2 * (MT.Km * MT.Δ / MT.E)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block, solveRevAux, alpha, he1_def, he2_def]
    · field_simp; linear_combination hU_eq
    · field_simp
    · field_simp
    · field_simp
  have hv : (block g e (solveRevAux g e MT).2.1)ᵀ =
      !![e1⁻¹, f * (-MT.P / MT.E) / e1; MT.m31, f] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block, solveRevAux, alpha, he1_def, hf_def]
    · field_simp; linear_combination hV_eq
    · field_simp
  have hw : (block g e (solveRevAux g e MT).2.2)ᵀ =
      !![e2⁻¹, MT.T / MT.Km / e2; MT.m32 / f, MT.m33 / f] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block, solveRevAux, alpha, he2_def, hf_def]
    · field_simp; linear_combination hW_eq
    · field_simp
    · field_simp
    · field_simp
  have hprod := base_factor_eq MT hE hK e1 e2 f he1 he2 hf
  dsimp only at hprod
  rw [← hu, ← hv, ← hw] at hprod
  have htr := congrArg Matrix.transpose hprod
  rw [emb_transpose_fwd_rev] at htr
  simp only [Matrix.transpose_transpose] at htr
  rw [reverse_product] at htr
  refine Entries.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa [hMT_def, Entries.tr] using congrFun (congrFun htr 0) 0
  · simpa [hMT_def, Entries.tr] using congrFun (congrFun htr 0) 1
  · simpa [hMT_def, Entries.tr] using congrFun (congrFun htr 0) 2
  · simpa [hMT_def, Entries.tr] using congrFun (congrFun htr 1) 0
  · simpa [hMT_def, Entries.tr] using congrFun (congrFun htr 1) 1
  · simpa [hMT_def, Entries.tr] using congrFun (congrFun htr 1) 2
  · simpa [hMT_def, Entries.tr] using congrFun (congrFun htr 2) 0
  · simpa [hMT_def, Entries.tr] using congrFun (congrFun htr 2) 1
  · simpa [hMT_def, Entries.tr] using congrFun (congrFun htr 2) 2

/-- On the principal open set of `rguard`, `solveRev g e` is a left inverse of `reverse g e`. -/
theorem solveRev_reverse {g e : K} (he : e ≠ 0) (q : Triple (Label K))
    (h : (reverse g e q).rguard g e ≠ 0) :
    solveRev g e (reverse g e q) = q := by
  obtain ⟨⟨t1, b1, d1⟩, ⟨t2, b2, d2⟩, ⟨t3, b3, d3⟩⟩ := q
  unfold solveRev
  unfold Entries.rguard at h
  generalize hMT : (reverse g e ((t1, b1, d1), (t2, b2, d2), (t3, b3, d3))).tr = M at h ⊢
  set a1 := 1 + g * t1 + e * t1 * d1 with ha1
  set a2 := 1 + g * t2 + e * t2 * d2 with ha2
  set a3 := 1 + g * t3 + e * t3 * d3 with ha3
  set dt1 := a1 - b1 * t1 with hdt1
  set dt3 := a3 - b3 * t3 with hdt3
  have e11 : M.m11 = a2 * a1 := by rw [← hMT]; rfl
  have e12 : M.m12 = b3 * (t2 * d2) * a1 + a3 * (t1 * d1) := by rw [← hMT]; rfl
  have e13 : M.m13 = d3 * (t2 * d2) * a1 + (t3 * d3) * (t1 * d1) := by rw [← hMT]; rfl
  have e21 : M.m21 = a2 * b1 := by rw [← hMT]; rfl
  have e22 : M.m22 = b3 * (t2 * d2) * b1 + a3 * d1 := by rw [← hMT]; rfl
  have e23 : M.m23 = d3 * (t2 * d2) * b1 + (t3 * d3) * d1 := by rw [← hMT]; rfl
  have e31 : M.m31 = b2 := by rw [← hMT]; rfl
  have e32 : M.m32 = b3 * d2 := by rw [← hMT]; rfl
  have e33 : M.m33 = d3 * d2 := by rw [← hMT]; rfl
  set Qr := d2 * t2 * a1 - d1 * g * t1 * t3 with hQr
  clear_value a1 a2 a3 dt1 dt3 Qr
  have eN : M.N = t1 * d1 * d2 * d3 * dt3 := by
    rw [Entries.N, e12, e33, e13, e32, hdt3]; ring
  have eΔ : M.Δ = d1 * d2 * d3 * dt3 := by
    rw [Entries.Δ, e22, e33, e23, e32, hdt3]; ring
  have eE : M.E = d1 * d2 * d3 * a2 * dt1 * dt3 := by
    rw [Entries.E, e11, eΔ, e21, eN, hdt1]; ring
  have eK : M.Km = d1 * a2 * a3 * dt1 := by
    rw [Entries.Km, e11, e22, e12, e21, hdt1]; ring
  have eT : M.T = d1 * (t3 * d3) * a2 * dt1 := by
    rw [Entries.T, e11, e23, e13, e21, hdt1]; ring
  have eP : M.P = -(d1 * (t2 * d2) * d3 * dt1 * dt3) := by
    rw [Entries.P, e12, e23, e13, e22, hdt1, hdt3]; ring
  have eHR : M.HR g = -(d1 * d2 * d3 ^ 2 * a2 * dt1 * dt3 * Qr) := by
    rw [Entries.HR, e11, e33, eP, eN, eT, hQr]; ring
  have eR1 : M.R1 g e = -(d1 ^ 3 * d2 ^ 3 * d3 ^ 4 * a2 * dt1 ^ 2 * dt3 ^ 3 * Qr) := by
    rw [Entries.R1, Entries.Du, Entries.Ev, Entries.Fw, e33, eE, eP, eN, eΔ, eT, eK,
      hQr, ha1, ha2, ha3]; ring
  have eR2 : M.R2 g e = e * d1 ^ 3 * d2 ^ 2 * d3 ^ 3 * a2 ^ 2 * dt1 ^ 2 * dt3 ^ 2 * Qr := by
    rw [Entries.R2, Entries.Du, Entries.Ev, Entries.Fw, e11, e33, eE, eP, eN, eΔ, eT, eK,
      hQr, ha1, ha2, ha3]; ring
  have eR3 : M.R3 g e = e * d1 ^ 2 * d2 ^ 2 * d3 ^ 2 * a2 * dt1 * dt3 ^ 2 * Qr := by
    rw [Entries.R3, Entries.Du, Entries.Ev, Entries.Fw, e11, eE, eP, eN, eΔ, eK, eT,
      hQr, ha1, ha2, ha3]; ring
  simp only [Entries.rguardAux, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h33, hΔ⟩, hE⟩, -⟩, hHR⟩, hR1⟩, hR2⟩, hR3⟩, -⟩ := h
  simp only [solveRevAux, Prod.mk.injEq]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, e31, ?_⟩, ?_, ?_, ?_⟩
  · refine (div_eq_iff hΔ).mpr ?_; rw [eN, eΔ]; ring
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero hE hΔ) hHR)).mpr ?_
    rw [e21, eR1, eE, eΔ, eHR]; ring
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero he hE) hHR)).mpr ?_
    rw [eR2, eE, eHR]; ring
  · refine (div_eq_iff hR1).mpr ?_; rw [eP, eΔ, eHR, eR1]; ring
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero he hΔ) hHR)).mpr ?_
    rw [e33, eR3, eΔ, eHR]; ring
  · refine (div_eq_iff hR2).mpr ?_; rw [eT, eR3, eR2]; ring
  · refine (div_eq_iff (mul_ne_zero h33 hR3)).mpr ?_; rw [e32, eΔ, eHR, e33, eR3]; ring
  · refine (div_eq_iff hR3).mpr ?_; rw [eΔ, eHR, eR3]; ring

theorem local_iff {g e : K} (hg : g ≠ 0) (q : Triple (Label K)) (hq : Domain g e q)
    (q' : Triple (Label K)) :
    LocalEquation (block g e) q q' ↔ q' = localMap g e q := by
  rw [localEquation_iff]
  constructor
  · intro h; rw [localMap, ← h]; exact (solve_forward hg q' (h ▸ hq)).symm
  · rintro rfl; exact forward_solve hg hq

theorem inverse_local_iff {g e : K} (he : e ≠ 0) (q' : Triple (Label K)) (hq' : InvDomain g e q')
    (q : Triple (Label K)) :
    LocalEquation (block g e) q q' ↔ q = invMap g e q' := by
  rw [localEquation_iff]
  constructor
  · intro h; rw [invMap, h]; exact (solveRev_reverse he q (h ▸ hq')).symm
  · rintro rfl; exact (reverse_solveRev he hq').symm

theorem det_ne_zero_of_domain (g e : K) (q : Triple (Label K)) (hq : Domain g e q) :
    (block g e q.1).det ≠ 0 ∧ (block g e q.2.1).det ≠ 0 ∧ (block g e q.2.2).det ≠ 0 := by
  obtain ⟨x, y, z⟩ := q
  have h := right_ne_zero_of_mul hq
  rw [det_reverse] at h
  simp only [block_det]
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h),
    right_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

theorem localMap_det_ne_zero {g e : K} (hg : g ≠ 0) (q : Triple (Label K)) (hq : Domain g e q) :
    (block g e (localMap g e q).1).det ≠ 0 ∧ (block g e (localMap g e q).2.1).det ≠ 0 ∧
      (block g e (localMap g e q).2.2).det ≠ 0 := by
  have h := right_ne_zero_of_mul hq
  have hf : forward g e (localMap g e q) = reverse g e q := forward_solve hg hq
  rw [← hf] at h
  generalize localMap g e q = t at h ⊢
  obtain ⟨u, v, w⟩ := t
  rw [det_forward] at h
  simp only [block_det]
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h),
    right_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

theorem det_ne_zero_of_invDomain (g e : K) (q' : Triple (Label K)) (hq' : InvDomain g e q') :
    (block g e q'.1).det ≠ 0 ∧ (block g e q'.2.1).det ≠ 0 ∧ (block g e q'.2.2).det ≠ 0 := by
  obtain ⟨u, v, w⟩ := q'
  have h := right_ne_zero_of_mul hq'
  rw [Entries.det_tr, det_forward] at h
  simp only [block_det]
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h),
    right_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

theorem invMap_det_ne_zero {g e : K} (he : e ≠ 0) (q' : Triple (Label K)) (hq' : InvDomain g e q') :
    (block g e (invMap g e q').1).det ≠ 0 ∧ (block g e (invMap g e q').2.1).det ≠ 0 ∧
      (block g e (invMap g e q').2.2).det ≠ 0 := by
  have h := right_ne_zero_of_mul hq'
  rw [Entries.det_tr] at h
  have hf : reverse g e (invMap g e q') = forward g e q' := reverse_solveRev he hq'
  rw [← hf] at h
  generalize invMap g e q' = t at h ⊢
  obtain ⟨x, y, z⟩ := t
  rw [det_reverse] at h
  simp only [block_det]
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h),
    right_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

end IntegrableSystems.Simplex.ThreeFold.Fam3
