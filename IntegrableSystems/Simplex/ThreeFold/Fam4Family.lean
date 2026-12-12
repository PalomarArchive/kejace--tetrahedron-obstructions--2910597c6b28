module

public import IntegrableSystems.Simplex.ThreeFold.ProjectiveRigid
public import Mathlib.Tactic

/-!
# Family 4 (the homogeneous quadratic cone): `a d + β b c + γ b d + δ c d = 0`

In the polynomial chart on `𝔸³` with coordinates `(p, c, d)` (where `b = p d`), the shared block is

    A_{β,γ,δ}(p, c, d) = [[-(β p c + γ p d + δ c), p d], [c, d]].

Every member with `β γ δ ≠ 0` is a homogeneous quadratic cone in Class `B₄` (its Newton polytope
projects under `π_b(i, j, k, l) = (i + j, k - j, l + j)` onto `B₄` with a 2-point fiber `{ad, bc}`).
Its determinant is `-d ((β + 1) p c + γ p d + δ c)`.

Main results, for every field `K` and every `γ ≠ 0`, `δ ≠ 0`:

* `localEquation_iff`: the local equation says `forward β γ δ q' = reverse β γ δ q`.
* `forward_solve`, `solve_forward`: on the principal open set `guard ≠ 0`, `forward` and `solve`
  are mutually inverse (proved cleanly by factoring through the minor-based base factorization).
* `local_iff`: for every input in `Domain β γ δ`, a candidate output solves the local equation
  if and only if it equals `localMap β γ δ` of the input.
* `inverse_local_iff`: transpose exchanges `γ ↔ δ` via `swap (p, c, d) = (c / d, p * d, d)`, so
  for every output in `InvDomain β γ δ`, a candidate input solves the local equation if and only
  if it equals `invMap β γ δ` of the output.
* `projRightRigidAt`, `projLeftRigidAt`: every member is projectively right- and left-rigid
  (away from `{p = 0}`, `{c = 0}`, `{d = 0}`), so on any state the endpoints agree up to scalar
  in slots `0` and `5`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.Fam4

open Matrix
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.GaugeClass
open IntegrableSystems.Simplex.ThreeFold

/-- A label `(p, c, d)` in the polynomial chart of `a d + β b c + γ b d + δ c d = 0`. -/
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

omit [CommRing R] in
@[simp] theorem tr_tr (M : Entries R) : M.tr.tr = M := rfl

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

def Su (β δ : R) (M : Entries R) : R := M.m11 * M.Δ + β * M.m21 * M.N + δ * M.m21 * M.Δ
def Sw (β γ : R) (M : Entries R) : R := M.m33 * M.Km + β * M.m32 * M.T + γ * M.m33 * M.T
def Sv (β : R) (M : Entries R) : R := M.E - β * M.m31 * M.P
def Q4 (β γ δ : R) (M : Entries R) : R :=
  M.m32 * M.m33 * M.P * M.Su β δ - M.m31 * M.N * M.Δ * M.Sw β γ

/-- The guard polynomial whose nonvanishing defines the domain of `solve β γ δ`. -/
def guard (β γ δ : R) (M : Entries R) : R :=
  M.m32 * M.m33 * M.N * M.Δ * M.E * M.Km * M.Su β δ * M.Sw β γ * M.Sv β * M.Q4 β γ δ * M.det

end Entries

/-- The `(0,0)` entry `-(β p c + γ p d + δ c)` of a block. -/
def alpha (β γ δ : R) (l : Label R) : R := -(β * l.1 * l.2.1 + γ * l.1 * l.2.2 + δ * l.2.1)

/-- The determinant of a block, as a polynomial in its label. -/
def blockDet (β γ δ : R) (l : Label R) : R :=
  alpha β γ δ l * l.2.2 - l.1 * l.2.2 * l.2.1

/-- The entries of `A₁₂(u) A₁₃(v) A₂₃(w)`. -/
def forward (β γ δ : R) : Triple (Label R) → Entries R
  | (u, v, w) =>
    let a1 := alpha β γ δ u; let b1 := u.1 * u.2.2; let c1 := u.2.1; let d1 := u.2.2
    let a2 := alpha β γ δ v; let b2 := v.1 * v.2.2; let c2 := v.2.1; let d2 := v.2.2
    let a3 := alpha β γ δ w; let b3 := w.1 * w.2.2; let c3 := w.2.1; let d3 := w.2.2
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
def reverse (β γ δ : R) : Triple (Label R) → Entries R
  | (x, y, z) =>
    let a1 := alpha β γ δ x; let b1 := x.1 * x.2.2; let c1 := x.2.1; let d1 := x.2.2
    let a2 := alpha β γ δ y; let b2 := y.1 * y.2.2; let c2 := y.2.1; let d2 := y.2.2
    let a3 := alpha β γ δ z; let b3 := z.1 * z.2.2; let c3 := z.2.1; let d3 := z.2.2
    { m11 := a2 * a1
      m12 := a2 * b1
      m13 := b2
      m21 := b3 * c2 * a1 + a3 * c1
      m22 := b3 * c2 * b1 + a3 * d1
      m23 := b3 * d2
      m31 := d3 * c2 * a1 + c3 * c1
      m32 := d3 * c2 * b1 + c3 * d1
      m33 := d3 * d2 }

theorem det_forward (β γ δ : R) (u v w : Label R) :
    (forward β γ δ (u, v, w)).det = blockDet β γ δ u * blockDet β γ δ v * blockDet β γ δ w := by
  simp only [forward, Entries.det, blockDet]
  ring

theorem det_reverse (β γ δ : R) (x y z : Label R) :
    (reverse β γ δ (x, y, z)).det = blockDet β γ δ x * blockDet β γ δ y * blockDet β γ δ z := by
  simp only [reverse, Entries.det, blockDet]
  ring

end Polynomial

variable {K : Type*} [Field K]

/-- The block `[[-(β p c + γ p d + δ c), p d], [c, d]]`. -/
def block (β γ δ : K) (l : Label K) : Matrix (Fin 2) (Fin 2) K :=
  !![alpha β γ δ l, l.1 * l.2.2; l.2.1, l.2.2]

theorem block_det (β γ δ : K) (l : Label K) : (block β γ δ l).det = blockDet β γ δ l := by
  simp [block, Matrix.det_fin_two, blockDet]

theorem d_ne_zero_of_blockDet_ne_zero {β γ δ : K} {l : Label K} (h : blockDet β γ δ l ≠ 0) :
    l.2.2 ≠ 0 := by
  intro hd
  apply h
  simp [blockDet, hd]

/-- The rational transpose involution `(p, c, d) ↦ (c / d, p * d, d)` on labels with `d ≠ 0`. -/
def swap (l : Label K) : Label K := (l.2.1 / l.2.2, l.1 * l.2.2, l.2.2)

def swapTriple (q : Triple (Label K)) : Triple (Label K) := (swap q.1, swap q.2.1, swap q.2.2)

theorem swap_swap {l : Label K} (hd : l.2.2 ≠ 0) : swap (swap l) = l := by
  obtain ⟨p, c, d⟩ := l
  simp only at hd
  simp only [swap]
  refine Prod.ext (by field_simp) (Prod.ext (by field_simp) rfl)

theorem block_swap (β γ δ : K) {l : Label K} (hd : l.2.2 ≠ 0) :
    block β δ γ (swap l) = (block β γ δ l)ᵀ := by
  obtain ⟨p, c, d⟩ := l
  simp only at hd
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block, swap, alpha]
  · field_simp; ring
  · field_simp

/-- The explicit rational inverse of `forward β γ δ`. -/
def solve (β γ δ : K) (M : Entries K) : Triple (Label K) :=
  ((M.N / M.Δ,
    M.m21 * M.N * M.Δ * M.Sv β * M.Sw β γ / (M.E * δ * M.Q4 β γ δ),
    -(M.Δ * M.Sv β * M.Su β δ * M.Sw β γ) / (M.E * γ * δ * M.Q4 β γ δ)),
   (-(δ * M.P * M.Q4 β γ δ) / (M.N * M.Δ * M.Sv β * M.Sw β γ),
    M.m31,
    M.m32 * M.m33 * M.Sv β * M.Su β δ / (γ * M.Q4 β γ δ)),
   (-(δ * M.m32 * M.T) / M.Sw β γ,
    γ * M.Q4 β γ δ / (M.m33 * M.Sv β * M.Su β δ),
    γ * M.Q4 β γ δ / (M.m32 * M.Sv β * M.Su β δ)))

/-- The explicit rational local map. -/
def localMap (β γ δ : K) (q : Triple (Label K)) : Triple (Label K) :=
  solve β γ δ (reverse β γ δ q)

/-- The explicit rational inverse local map (via transposition, which swaps `γ ↔ δ`). -/
def invMap (β γ δ : K) (q' : Triple (Label K)) : Triple (Label K) :=
  swapTriple (solve β δ γ (forward β γ δ q').tr)

/-- Domain of the local map. -/
def Domain (β γ δ : K) (q : Triple (Label K)) : Prop :=
  (reverse β γ δ q).guard β γ δ ≠ 0

/-- Domain of the inverse local map. -/
def InvDomain (β γ δ : K) (q' : Triple (Label K)) : Prop :=
  (forward β γ δ q').tr.guard β δ γ ≠ 0

private theorem forward_product (β γ δ : K) (u v w : Label K) :
    emb12 (block β γ δ u) * emb13 (block β γ δ v) * emb23 (block β γ δ w) =
      let M := forward β γ δ (u, v, w)
      !![M.m11, M.m12, M.m13; M.m21, M.m22, M.m23; M.m31, M.m32, M.m33] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, forward, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem reverse_product (β γ δ : K) (x y z : Label K) :
    emb23 (block β γ δ z) * emb13 (block β γ δ y) * emb12 (block β γ δ x) =
      let M := reverse β γ δ (x, y, z)
      !![M.m11, M.m12, M.m13; M.m21, M.m22, M.m23; M.m31, M.m32, M.m33] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, reverse, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]

theorem localEquation_iff (β γ δ : K) (q q' : Triple (Label K)) :
    LocalEquation (block β γ δ) q q' ↔ forward β γ δ q' = reverse β γ δ q := by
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

/-- Helper: the minor-based base factorization of any `3 × 3` matrix `M` with `E, K ≠ 0`
recovers `M` identically (independent of `β, γ, δ`). -/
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

/-- On the principal open set of `guard`, `solve β γ δ` is a right inverse of `forward β γ δ`. -/
theorem forward_solve {β γ δ : K} (hγ : γ ≠ 0) (hδ : δ ≠ 0) {M : Entries K}
    (hM : M.guard β γ δ ≠ 0) :
    forward β γ δ (solve β γ δ M) = M := by
  simp only [Entries.guard, mul_ne_zero_iff] at hM
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h32, h33⟩, hN⟩, hΔ⟩, hE⟩, hK⟩, hSu⟩, hSw⟩, hSv⟩, hQ4⟩, -⟩ := hM
  set e1 : K := M.N * M.Δ * M.Sv β * M.Sw β γ / (M.E * δ * M.Q4 β γ δ) with he1_def
  set e2 : K := -(M.Sv β * M.Su β δ * M.Sw β γ) / (M.Km * γ * δ * M.Q4 β γ δ) with he2_def
  set f  : K := M.m32 * M.m33 * M.Sv β * M.Su β δ / (γ * M.Q4 β γ δ) with hf_def
  have he1 : e1 ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hN hΔ) hSv) hSw)
    (mul_ne_zero (mul_ne_zero hE hδ) hQ4)
  have he2 : e2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hSv hSu) hSw))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hK hγ) hδ) hQ4)
  have hf : f ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h32 h33) hSv) hSu)
    (mul_ne_zero hγ hQ4)
  have hu : block β γ δ (solve β γ δ M).1 =
      !![e1 * M.m11, e2 * (M.Km * M.N / M.E); e1 * M.m21, e2 * (M.Km * M.Δ / M.E)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block, solve, alpha, he1_def, he2_def]
    · have hSu' : M.Su β δ = M.m11 * M.Δ + β * M.m21 * M.N + δ * M.m21 * M.Δ := rfl
      field_simp; rw [hSu']; ring
    · field_simp
    · field_simp
    · field_simp
  have hv : block β γ δ (solve β γ δ M).2.1 =
      !![e1⁻¹, f * (-M.P / M.E) / e1; M.m31, f] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block, solve, alpha, he1_def, hf_def]
    · have hSv' : M.Sv β = M.E - β * M.m31 * M.P := rfl
      have hQ4' : M.Q4 β γ δ = M.m32 * M.m33 * M.P * M.Su β δ - M.m31 * M.N * M.Δ * M.Sw β γ := rfl
      field_simp; rw [hQ4', hSv']; ring
    · field_simp
  have hw : block β γ δ (solve β γ δ M).2.2 =
      !![e2⁻¹, M.T / M.Km / e2; M.m32 / f, M.m33 / f] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block, solve, alpha, he2_def, hf_def]
    · have hSw' : M.Sw β γ = M.m33 * M.Km + β * M.m32 * M.T + γ * M.m33 * M.T := rfl
      field_simp; rw [hSw']; ring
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

/-- On the principal open set of `guard`, `solve β γ δ` is a left inverse of `forward β γ δ`. -/
theorem solve_forward {β γ δ : K} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (q' : Triple (Label K))
    (h : (forward β γ δ q').guard β γ δ ≠ 0) :
    solve β γ δ (forward β γ δ q') = q' := by
  obtain ⟨⟨p1, c1, d1⟩, ⟨p2, c2, d2⟩, ⟨p3, c3, d3⟩⟩ := q'
  generalize hM : forward β γ δ ((p1, c1, d1), (p2, c2, d2), (p3, c3, d3)) = M at h ⊢
  set a1 := -(β * p1 * c1 + γ * p1 * d1 + δ * c1) with ha1
  set a2 := -(β * p2 * c2 + γ * p2 * d2 + δ * c2) with ha2
  set a3 := -(β * p3 * c3 + γ * p3 * d3 + δ * c3) with ha3
  set dt1 := a1 - p1 * c1 with hdt1
  set dt3 := a3 - p3 * c3 with hdt3
  have e11 : M.m11 = a1 * a2 := by rw [← hM]; rfl
  have e12 : M.m12 = p1 * d1 * a3 + a1 * (p2 * d2) * c3 := by rw [← hM]; rfl
  have e13 : M.m13 = p1 * d1 * (p3 * d3) + a1 * (p2 * d2) * d3 := by rw [← hM]; rfl
  have e21 : M.m21 = c1 * a2 := by rw [← hM]; rfl
  have e22 : M.m22 = d1 * a3 + c1 * (p2 * d2) * c3 := by rw [← hM]; rfl
  have e23 : M.m23 = d1 * (p3 * d3) + c1 * (p2 * d2) * d3 := by rw [← hM]; rfl
  have e31 : M.m31 = c2 := by rw [← hM]; rfl
  have e32 : M.m32 = d2 * c3 := by rw [← hM]; rfl
  have e33 : M.m33 = d2 * d3 := by rw [← hM]; rfl
  clear_value a1 a2 a3 dt1 dt3
  have eN : M.N = p1 * d1 * d2 * d3 * dt3 := by
    rw [Entries.N, e12, e33, e13, e32, hdt3]; ring
  have eΔ : M.Δ = d1 * d2 * d3 * dt3 := by
    rw [Entries.Δ, e22, e33, e23, e32, hdt3]; ring
  have eE : M.E = d1 * d2 * d3 * a2 * dt1 * dt3 := by
    rw [Entries.E, e11, eΔ, e21, eN, hdt1]; ring
  have eK : M.Km = d1 * a2 * a3 * dt1 := by
    rw [Entries.Km, e11, e22, e12, e21, hdt1]; ring
  have eT : M.T = d1 * p3 * d3 * a2 * dt1 := by
    rw [Entries.T, e11, e23, e13, e21, hdt1]; ring
  have eP : M.P = -(d1 * p2 * d2 * d3 * dt1 * dt3) := by
    rw [Entries.P, e12, e23, e13, e22, hdt1, hdt3]; ring
  have eSu : M.Su β δ = -(γ * p1 * d1 ^ 2 * d2 * d3 * a2 * dt3) := by
    rw [Entries.Su, e11, eΔ, e21, eN, ha1]; ring
  have eSw : M.Sw β γ = -(δ * c3 * d1 * d2 * d3 * a2 * dt1) := by
    rw [Entries.Sw, e33, eK, e32, eT, ha3]; ring
  have eSv : M.Sv β = -(d1 * d2 * d3 * (δ * c2 + γ * p2 * d2) * dt1 * dt3) := by
    rw [Entries.Sv, eE, e31, eP, ha2]; ring
  have eQ4 : M.Q4 β γ δ =
      p1 * c3 * d1 ^ 3 * d2 ^ 3 * d3 ^ 3 * (δ * c2 + γ * p2 * d2) * a2 * dt1 * dt3 ^ 2 := by
    rw [Entries.Q4, e32, e33, eP, eSu, e31, eN, eΔ, eSw]; ring
  simp only [Entries.guard, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h32, h33⟩, hN⟩, hΔ⟩, hE⟩, -⟩, hSu⟩, hSw⟩, hSv⟩, hQ4⟩, -⟩ := h
  simp only [solve, Prod.mk.injEq]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, e31, ?_⟩, ?_, ?_, ?_⟩
  · refine (div_eq_iff hΔ).mpr ?_; rw [eN, eΔ]; ring
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero hE hδ) hQ4)).mpr ?_
    rw [e21, eN, eΔ, eSv, eSw, eE, eQ4]; ring
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hE hγ) hδ) hQ4)).mpr ?_
    rw [eΔ, eSv, eSu, eSw, eE, eQ4]; ring
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hN hΔ) hSv) hSw)).mpr ?_
    rw [eP, eQ4, eN, eΔ, eSv, eSw]; ring
  · refine (div_eq_iff (mul_ne_zero hγ hQ4)).mpr ?_
    rw [e32, e33, eSv, eSu, eQ4]; ring
  · refine (div_eq_iff hSw).mpr ?_; rw [e32, eT, eSw]; ring
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero h33 hSv) hSu)).mpr ?_
    rw [eQ4, e33, eSv, eSu]; ring
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero h32 hSv) hSu)).mpr ?_
    rw [eQ4, e32, eSv, eSu]; ring

/-- Generic local uniqueness of the output, pointwise form. -/
theorem local_iff {β γ δ : K} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (q : Triple (Label K))
    (hq : Domain β γ δ q) (q' : Triple (Label K)) :
    LocalEquation (block β γ δ) q q' ↔ q' = localMap β γ δ q := by
  rw [localEquation_iff]
  constructor
  · intro h
    rw [localMap, ← h]
    exact (solve_forward hγ hδ q' (h ▸ hq)).symm
  · rintro rfl
    exact forward_solve hγ hδ hq

/-- Transposing the local equation for `(β, γ, δ)` gives the reversed local equation for `(β, δ, γ)`
on `swapTriple`. -/
private theorem emb_transpose_fwd_rev (M₁ M₂ M₃ : Matrix (Fin 2) (Fin 2) K) :
    (emb12 M₁ * emb13 M₂ * emb23 M₃)ᵀ = emb23 M₃ᵀ * emb13 M₂ᵀ * emb12 M₁ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

private theorem emb_transpose_rev_fwd (M₁ M₂ M₃ : Matrix (Fin 2) (Fin 2) K) :
    (emb23 M₃ * emb13 M₂ * emb12 M₁)ᵀ = emb12 M₁ᵀ * emb13 M₂ᵀ * emb23 M₃ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

private theorem localEquation_transpose_iff {β γ δ : K} {q q' : Triple (Label K)}
    (hd1 : q.1.2.2 ≠ 0) (hd2 : q.2.1.2.2 ≠ 0) (hd3 : q.2.2.2.2 ≠ 0)
    (hd1' : q'.1.2.2 ≠ 0) (hd2' : q'.2.1.2.2 ≠ 0) (hd3' : q'.2.2.2.2 ≠ 0) :
    LocalEquation (block β γ δ) q q' ↔
      LocalEquation (block β δ γ) (swapTriple q') (swapTriple q) := by
  unfold LocalEquation
  simp only [swapTriple, block_swap β γ δ hd1, block_swap β γ δ hd2, block_swap β γ δ hd3,
    block_swap β γ δ hd1', block_swap β γ δ hd2', block_swap β γ δ hd3']
  rw [← emb_transpose_fwd_rev, ← emb_transpose_rev_fwd]
  constructor
  · intro h; rw [h]
  · intro h; exact Matrix.transpose_inj.mp h.symm

/-- On `Domain`, all three input blocks are invertible. -/
theorem det_ne_zero_of_domain (β γ δ : K) (q : Triple (Label K)) (hq : Domain β γ δ q) :
    (block β γ δ q.1).det ≠ 0 ∧ (block β γ δ q.2.1).det ≠ 0 ∧ (block β γ δ q.2.2).det ≠ 0 := by
  obtain ⟨x, y, z⟩ := q
  have h := right_ne_zero_of_mul hq
  rw [det_reverse] at h
  simp only [block_det]
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h),
    right_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

/-- On `Domain`, all three output blocks are invertible. -/
theorem localMap_det_ne_zero {β γ δ : K} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (q : Triple (Label K))
    (hq : Domain β γ δ q) :
    (block β γ δ (localMap β γ δ q).1).det ≠ 0 ∧
      (block β γ δ (localMap β γ δ q).2.1).det ≠ 0 ∧
      (block β γ δ (localMap β γ δ q).2.2).det ≠ 0 := by
  have h := right_ne_zero_of_mul hq
  have hf : forward β γ δ (localMap β γ δ q) = reverse β γ δ q := forward_solve hγ hδ hq
  rw [← hf] at h
  generalize localMap β γ δ q = t at h ⊢
  obtain ⟨u, v, w⟩ := t
  rw [det_forward] at h
  simp only [block_det]
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h),
    right_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

/-- On `InvDomain`, all three output blocks are invertible. -/
theorem det_ne_zero_of_invDomain (β γ δ : K) (q' : Triple (Label K)) (hq' : InvDomain β γ δ q') :
    (block β γ δ q'.1).det ≠ 0 ∧ (block β γ δ q'.2.1).det ≠ 0 ∧ (block β γ δ q'.2.2).det ≠ 0 := by
  obtain ⟨u, v, w⟩ := q'
  have h := right_ne_zero_of_mul hq'
  rw [Entries.det_tr, det_forward] at h
  simp only [block_det]
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h),
    right_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

theorem reverse_swapTriple (β γ δ : K) {q' : Triple (Label K)}
    (hd1 : q'.1.2.2 ≠ 0) (hd2 : q'.2.1.2.2 ≠ 0) (hd3 : q'.2.2.2.2 ≠ 0) :
    reverse β δ γ (swapTriple q') = (forward β γ δ q').tr := by
  have hprod : emb23 (block β δ γ (swap q'.2.2)) * emb13 (block β δ γ (swap q'.2.1)) *
      emb12 (block β δ γ (swap q'.1)) =
      (emb12 (block β γ δ q'.1) * emb13 (block β γ δ q'.2.1) * emb23 (block β γ δ q'.2.2))ᵀ := by
    rw [block_swap β γ δ hd1, block_swap β γ δ hd2, block_swap β γ δ hd3, emb_transpose_fwd_rev]
  rw [reverse_product, forward_product] at hprod
  refine Entries.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa [Entries.tr, swapTriple] using congrArg (fun M ↦ M 0 0) hprod
  · simpa [Entries.tr, swapTriple] using congrArg (fun M ↦ M 0 1) hprod
  · simpa [Entries.tr, swapTriple] using congrArg (fun M ↦ M 0 2) hprod
  · simpa [Entries.tr, swapTriple] using congrArg (fun M ↦ M 1 0) hprod
  · simpa [Entries.tr, swapTriple] using congrArg (fun M ↦ M 1 1) hprod
  · simpa [Entries.tr, swapTriple] using congrArg (fun M ↦ M 1 2) hprod
  · simpa [Entries.tr, swapTriple] using congrArg (fun M ↦ M 2 0) hprod
  · simpa [Entries.tr, swapTriple] using congrArg (fun M ↦ M 2 1) hprod
  · simpa [Entries.tr, swapTriple] using congrArg (fun M ↦ M 2 2) hprod

/-- Generic local uniqueness of the input, pointwise form. -/
theorem inverse_local_iff {β γ δ : K} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (q' : Triple (Label K))
    (hq' : InvDomain β γ δ q') (q : Triple (Label K)) :
    LocalEquation (block β γ δ) q q' ↔ q = invMap β γ δ q' := by
  have hdet' := det_ne_zero_of_invDomain β γ δ q' hq'
  have hd1' : q'.1.2.2 ≠ 0 :=
    d_ne_zero_of_blockDet_ne_zero (by rw [← block_det β γ δ]; exact hdet'.1)
  have hd2' : q'.2.1.2.2 ≠ 0 :=
    d_ne_zero_of_blockDet_ne_zero (by rw [← block_det β γ δ]; exact hdet'.2.1)
  have hd3' : q'.2.2.2.2 ≠ 0 :=
    d_ne_zero_of_blockDet_ne_zero (by rw [← block_det β γ δ]; exact hdet'.2.2)
  have hdom : Domain β δ γ (swapTriple q') := by
    rw [Domain, reverse_swapTriple β γ δ hd1' hd2' hd3']
    exact hq'
  have hinv_det := localMap_det_ne_zero hδ hγ (swapTriple q') hdom
  have hlm_eq : localMap β δ γ (swapTriple q') = solve β δ γ (forward β γ δ q').tr := by
    rw [localMap, reverse_swapTriple β γ δ hd1' hd2' hd3']
  have hd1_lm : (solve β δ γ (forward β γ δ q').tr).1.2.2 ≠ 0 :=
    d_ne_zero_of_blockDet_ne_zero (by rw [← block_det, ← hlm_eq]; exact hinv_det.1)
  have hd2_lm : (solve β δ γ (forward β γ δ q').tr).2.1.2.2 ≠ 0 :=
    d_ne_zero_of_blockDet_ne_zero (by rw [← block_det, ← hlm_eq]; exact hinv_det.2.1)
  have hd3_lm : (solve β δ γ (forward β γ δ q').tr).2.2.2.2 ≠ 0 :=
    d_ne_zero_of_blockDet_ne_zero (by rw [← block_det, ← hlm_eq]; exact hinv_det.2.2)
  constructor
  · intro hloc
    have hdet_q : (reverse β γ δ q).det ≠ 0 := by
      have hfeq := (localEquation_iff β γ δ q q').mp hloc
      rw [← hfeq, ← Entries.det_tr]
      exact right_ne_zero_of_mul hq'
    rw [det_reverse] at hdet_q
    have hd1 : q.1.2.2 ≠ 0 :=
      d_ne_zero_of_blockDet_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul hdet_q))
    have hd2 : q.2.1.2.2 ≠ 0 :=
      d_ne_zero_of_blockDet_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul hdet_q))
    have hd3 : q.2.2.2.2 ≠ 0 :=
      d_ne_zero_of_blockDet_ne_zero (right_ne_zero_of_mul hdet_q)
    have htr := (localEquation_transpose_iff hd1 hd2 hd3 hd1' hd2' hd3').mp hloc
    have hsw := (local_iff hδ hγ (swapTriple q') hdom (swapTriple q)).mp htr
    rw [hlm_eq] at hsw
    have hinv : swapTriple (swapTriple q) = q := by
      simp only [swapTriple, swap_swap hd1, swap_swap hd2, swap_swap hd3]
    rw [← hinv, hsw, invMap]
  · rintro rfl
    have hloc_lm := (local_iff hδ hγ (swapTriple q') hdom _).mpr rfl
    rw [hlm_eq] at hloc_lm
    have hinv_d1 : (invMap β γ δ q').1.2.2 ≠ 0 := hd1_lm
    have hinv_d2 : (invMap β γ δ q').2.1.2.2 ≠ 0 := hd2_lm
    have hinv_d3 : (invMap β γ δ q').2.2.2.2 ≠ 0 := hd3_lm
    have hsw_inv : swapTriple (invMap β γ δ q') = solve β δ γ (forward β γ δ q').tr := by
      simp only [invMap, swapTriple, swap_swap hd1_lm, swap_swap hd2_lm, swap_swap hd3_lm]
    exact (localEquation_transpose_iff hinv_d1 hinv_d2 hinv_d3 hd1' hd2' hd3').mpr
      (by rwa [hsw_inv])

theorem invMap_det_ne_zero {β γ δ : K} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (q' : Triple (Label K))
    (hq' : InvDomain β γ δ q') :
    (block β γ δ (invMap β γ δ q').1).det ≠ 0 ∧
      (block β γ δ (invMap β γ δ q').2.1).det ≠ 0 ∧
      (block β γ δ (invMap β γ δ q').2.2).det ≠ 0 := by
  have h := right_ne_zero_of_mul hq'
  rw [Entries.det_tr] at h
  have hloc := (inverse_local_iff hγ hδ q' hq' (invMap β γ δ q')).mpr rfl
  have hfeq := (localEquation_iff β γ δ (invMap β γ δ q') q').mp hloc
  rw [hfeq] at h
  generalize invMap β γ δ q' = t at h ⊢
  obtain ⟨x, y, z⟩ := t
  rw [det_reverse] at h
  simp only [block_det]
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h),
    right_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

/-! ### Projective rigidity of Family 4 -/

/-- Family 4 satisfies the defining cone equation `a d + β b c + γ b d + δ c d = 0`. -/
theorem cone_eq (β γ δ : K) (l : Label K) :
    block β γ δ l 0 0 * block β γ δ l 1 1 + β * block β γ δ l 0 1 * block β γ δ l 1 0 +
      γ * block β γ δ l 0 1 * block β γ δ l 1 1 + δ * block β γ δ l 1 0 * block β γ δ l 1 1 = 0 := by
  simp only [block, alpha, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- Family 4 is projectively right-rigid at every label with `p ≠ 0`, `d ≠ 0` (when `γ ≠ 0`). -/
theorem projRightRigidAt {β γ δ : K} (hγ : γ ≠ 0) (x : Label K)
    (hp : x.1 ≠ 0) (hd : x.2.2 ≠ 0) : ProjRightRigidAt (block β γ δ) x := by
  intro y s t hy
  have hx := cone_eq β γ δ x
  have hy_eq := cone_eq β γ δ y
  rw [hy] at hy_eq
  have e00 : (block β γ δ x * dg (s : K) (t : K)) 0 0 = block β γ δ x 0 0 * s := by
    simp [dg, Matrix.mul_apply, Fin.sum_univ_two]
  have e01 : (block β γ δ x * dg (s : K) (t : K)) 0 1 = block β γ δ x 0 1 * t := by
    simp [dg, Matrix.mul_apply, Fin.sum_univ_two]
  have e10 : (block β γ δ x * dg (s : K) (t : K)) 1 0 = block β γ δ x 1 0 * s := by
    simp [dg, Matrix.mul_apply, Fin.sum_univ_two]
  have e11 : (block β γ δ x * dg (s : K) (t : K)) 1 1 = block β γ δ x 1 1 * t := by
    simp [dg, Matrix.mul_apply, Fin.sum_univ_two]
  rw [e00, e01, e10, e11] at hy_eq
  have hdiff : ((t : K) - (s : K)) * ((t : K) * γ * (x.1 * x.2.2) * x.2.2) = 0 := by
    have hb : block β γ δ x 0 1 = x.1 * x.2.2 := rfl
    have hd' : block β γ δ x 1 1 = x.2.2 := rfl
    rw [hb, hd'] at hx hy_eq
    linear_combination hy_eq - (s : K) * (t : K) * hx
  have hne : (t : K) * γ * (x.1 * x.2.2) * x.2.2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero t.ne_zero hγ) (mul_ne_zero hp hd)) hd
  exact Units.ext (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hne)).symm

/-- Family 4 is projectively left-rigid at every label with `c ≠ 0`, `d ≠ 0` (when `δ ≠ 0`). -/
theorem projLeftRigidAt {β γ δ : K} (hδ : δ ≠ 0) (x : Label K)
    (hc : x.2.1 ≠ 0) (hd : x.2.2 ≠ 0) : ProjLeftRigidAt (block β γ δ) x := by
  intro y s t hy
  have hx := cone_eq β γ δ x
  have hy_eq := cone_eq β γ δ y
  rw [hy] at hy_eq
  have e00 : (dg (s : K) (t : K) * block β γ δ x) 0 0 = s * block β γ δ x 0 0 := by
    simp [dg, Matrix.mul_apply, Fin.sum_univ_two]
  have e01 : (dg (s : K) (t : K) * block β γ δ x) 0 1 = s * block β γ δ x 0 1 := by
    simp [dg, Matrix.mul_apply, Fin.sum_univ_two]
  have e10 : (dg (s : K) (t : K) * block β γ δ x) 1 0 = t * block β γ δ x 1 0 := by
    simp [dg, Matrix.mul_apply, Fin.sum_univ_two]
  have e11 : (dg (s : K) (t : K) * block β γ δ x) 1 1 = t * block β γ δ x 1 1 := by
    simp [dg, Matrix.mul_apply, Fin.sum_univ_two]
  rw [e00, e01, e10, e11] at hy_eq
  have hdiff : ((t : K) - (s : K)) * ((t : K) * δ * x.2.1 * x.2.2) = 0 := by
    have hc' : block β γ δ x 1 0 = x.2.1 := rfl
    have hd' : block β γ δ x 1 1 = x.2.2 := rfl
    rw [hc', hd'] at hx hy_eq
    linear_combination hy_eq - (s : K) * (t : K) * hx
  have hne : (t : K) * δ * x.2.1 * x.2.2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero t.ne_zero hδ) hc) hd
  exact Units.ext (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hne)).symm

end IntegrableSystems.Simplex.ThreeFold.Fam4
