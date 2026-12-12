module

public import IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
public import Mathlib.Tactic

/-!
# The hyperplane family `dmT`: `a (c + g b) = b c` inside `{d = 0}`

The label variety is `K²` with coordinates `(w, m)`, and the shared block is

    A_g(w, m) = [[w m (1 - g m), w m], [w (1 - g m), 0]],

a polynomial parametrization of the surface `a (c + g b) = b c` in the coordinate hyperplane
`{d = 0}` of `GL₂` (inverse chart: `w = c + g b`, `m = b / w`). Its determinant is
`-w² m (1 - g m)`.

For blocks with zero `(2,2)` entry both triple products have the same six possibly nonzero
entries, in positions `(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)`:

    A₁₂(u) A₁₃(v) A₂₃(w) = forward g (u, v, w),   A₂₃(z) A₁₃(y) A₁₂(x) = reverse g (x, y, z).

`solve g` and `solveRev g` are explicit rational inverses of `forward g` and `reverse g`
(closed forms checked by `scripts/cas/gauge_class8/dmt_forms.py`).

Main results, for every field `K` and every `g ≠ 0`:

* `localEquation_iff`: the local equation says `forward g q' = reverse g q`.
* `local_iff`: for every input in `Domain g`, a candidate output solves the local equation if and
  only if it equals `localMap g` of the input.
* `inverse_local_iff`: for every output in `InvDomain g`, a candidate input solves the local
  equation if and only if it equals `invMap g` of the output.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass8.DMT

open Matrix
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge

/-- A label is a pair `(w, m)`; the block is `[[w m (1 - g m), w m], [w (1 - g m), 0]]`. -/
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

/-- `e21 - g e11`; equals `w₁ (1 - g m₁)² a₂` on forward products. -/
def P : R := M.e21 - g * M.e11

/-- Equals `c₁ a₂ b₁ a₃` on forward products. -/
def S : R := M.e12 * M.e21 - M.e11 * M.e22

/-- Equals `g c₁ a₂ b₁ w₃ m₃²` on forward products. -/
def T : R := M.e13 * M.e21 - M.S

/-- Equals `w₂ P S e₁₃` on forward products. -/
def W : R := M.P g * M.S * M.e13 * M.e31 + M.e11 * M.e22 * M.T

/-- The polynomial whose nonvanishing defines the domain of `solve`. -/
def guard : R :=
  M.e11 * M.e21 * M.P g * M.S * M.T * M.W g * (M.e13 * M.e22 * M.e31)

/-- The guard without its factor `W`. -/
def guardRest : R := M.e11 * M.e21 * M.P g * M.S * M.T * (M.e13 * M.e22 * M.e31)

theorem guard_eq : M.guard g = M.guardRest g * M.W g := by
  simp only [guard, guardRest]
  ring

/-- Equals `n₁₂ - n₁₁ = g w₁ m₁² a₂` on reverse products. -/
def Q : R := M.e12 - M.e11

/-- Equals `a₃ c₁ a₂ b₁` on reverse products. -/
def Kq : R := M.e12 * M.e21 - M.e11 * M.e22

/-- Equals `a₂ b₁ c₁ w₃ (1 - g m₃)²` on reverse products. -/
def L : R := M.e12 * M.e31 - g * M.Kq

/-- Equals `w₂ Kq Q e₃₁ / g` on reverse products. -/
def V : R := M.e11 * M.e22 * M.L g + M.e13 * M.e31 * M.Kq * M.Q

/-- The polynomial whose nonvanishing defines the domain of `solveRev`. -/
def rguard : R :=
  M.e11 * M.e12 * M.Q * M.Kq * M.L g * M.V g * (M.e13 * M.e22 * M.e31)

/-- The reverse guard without its factor `V`. -/
def rguardRest : R := M.e11 * M.e12 * M.Q * M.Kq * M.L g * (M.e13 * M.e22 * M.e31)

theorem rguard_eq : M.rguard g = M.rguardRest g * M.V g := by
  simp only [rguard, rguardRest]
  ring

end Entries

/-- The entries of `A₁₂(u) A₁₃(v) A₂₃(w)`. -/
def forward : (R × R) × (R × R) × (R × R) → Entries R
  | ((w1, m1), (w2, m2), (w3, m3)) =>
    { e11 := w1 * m1 * (1 - g * m1) * (w2 * m2 * (1 - g * m2))
      e12 := w1 * m1 * (w3 * m3 * (1 - g * m3)) +
        w1 * m1 * (1 - g * m1) * (w2 * m2) * (w3 * (1 - g * m3))
      e13 := w1 * m1 * (w3 * m3)
      e21 := w1 * (1 - g * m1) * (w2 * m2 * (1 - g * m2))
      e22 := w1 * (1 - g * m1) * (w2 * m2) * (w3 * (1 - g * m3))
      e31 := w2 * (1 - g * m2) }

/-- The entries of `A₂₃(z) A₁₃(y) A₁₂(x)`. -/
def reverse : (R × R) × (R × R) × (R × R) → Entries R
  | ((w1, m1), (w2, m2), (w3, m3)) =>
    { e11 := w1 * m1 * (1 - g * m1) * (w2 * m2 * (1 - g * m2))
      e12 := w2 * m2 * (1 - g * m2) * (w1 * m1)
      e13 := w2 * m2
      e21 := w3 * m3 * (1 - g * m3) * (w1 * (1 - g * m1)) +
        w3 * m3 * (w2 * (1 - g * m2)) * (w1 * m1 * (1 - g * m1))
      e22 := w3 * m3 * (w2 * (1 - g * m2)) * (w1 * m1)
      e31 := w3 * (1 - g * m3) * (w1 * (1 - g * m1)) }

/-- Minus the determinant of a block, as a polynomial in its label. -/
def blockDet (l : R × R) : R := l.1 * l.2 * (l.1 * (1 - g * l.2))

theorem prod_forward (u v w : R × R) :
    (forward g (u, v, w)).e13 * (forward g (u, v, w)).e22 * (forward g (u, v, w)).e31 =
      blockDet g u * blockDet g v * blockDet g w := by
  obtain ⟨w1, m1⟩ := u
  obtain ⟨w2, m2⟩ := v
  obtain ⟨w3, m3⟩ := w
  simp only [forward, blockDet]
  ring

theorem prod_reverse (x y z : R × R) :
    (reverse g (x, y, z)).e13 * (reverse g (x, y, z)).e22 * (reverse g (x, y, z)).e31 =
      blockDet g x * blockDet g y * blockDet g z := by
  obtain ⟨w1, m1⟩ := x
  obtain ⟨w2, m2⟩ := y
  obtain ⟨w3, m3⟩ := z
  simp only [reverse, blockDet]
  ring

end Polynomial

variable {K : Type*} [Field K] (g : K)

/-- The block `[[w m (1 - g m), w m], [w (1 - g m), 0]]`. -/
def block (l : Label K) : Matrix (Fin 2) (Fin 2) K :=
  !![l.1 * l.2 * (1 - g * l.2), l.1 * l.2; l.1 * (1 - g * l.2), 0]

theorem block_det (l : Label K) : (block g l).det = -blockDet g l := by
  simp [block, Matrix.det_fin_two, blockDet]

theorem block_det_ne_zero {l : Label K} (h : blockDet g l ≠ 0) : (block g l).det ≠ 0 := by
  rw [block_det]
  exact neg_ne_zero.mpr h

/-- The explicit rational inverse of `forward g`. -/
def solve (M : Entries K) : Triple (Label K) :=
  ((g * M.e21 ^ 2 * M.W g / (M.P g * M.e11 * M.e22 * M.e31 * M.T), M.e11 / M.e21),
    (M.W g / (M.P g * M.S * M.e13), M.e11 * M.e22 * M.T / (g * M.W g)),
    (M.e13 ^ 2 * M.e22 * M.e31 * M.P g / M.W g, M.T / (g * M.e13 * M.e21)))

/-- The explicit rational inverse of `reverse g`. -/
def solveRev (M : Entries K) : Triple (Label K) :=
  ((g * M.e12 ^ 2 * M.V g / (M.Q * M.e11 * M.e13 * M.e22 * M.L g), M.Q / (g * M.e12)),
    (g * M.V g / (M.Kq * M.Q * M.e31), M.e13 * M.e31 * M.Kq * M.Q / (g * M.V g)),
    (M.e13 * M.e22 * M.e31 ^ 2 * M.Q / (g * M.V g), M.Kq / (M.e12 * M.e31)))

/-- The explicit rational local map: the output for input `q`. -/
def localMap (q : Triple (Label K)) : Triple (Label K) := solve g (reverse g q)

/-- The explicit rational inverse local map: the input for output `q'`. -/
def invMap (q' : Triple (Label K)) : Triple (Label K) := solveRev g (forward g q')

/-- The domain of the local map: a principal open subset of `K⁶`. -/
def Domain (q : Triple (Label K)) : Prop := (reverse g q).guard g ≠ 0

/-- The domain of the inverse local map: a principal open subset of `K⁶`. -/
def InvDomain (q' : Triple (Label K)) : Prop := (forward g q').rguard g ≠ 0

private theorem forward_product (w1 m1 w2 m2 w3 m3 : K) :
    emb12 (block g (w1, m1)) * emb13 (block g (w2, m2)) * emb23 (block g (w3, m3)) =
      !![w1 * m1 * (1 - g * m1) * (w2 * m2 * (1 - g * m2)),
          w1 * m1 * (w3 * m3 * (1 - g * m3)) +
            w1 * m1 * (1 - g * m1) * (w2 * m2) * (w3 * (1 - g * m3)),
          w1 * m1 * (w3 * m3);
        w1 * (1 - g * m1) * (w2 * m2 * (1 - g * m2)),
          w1 * (1 - g * m1) * (w2 * m2) * (w3 * (1 - g * m3)), 0;
        w2 * (1 - g * m2), 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem reverse_product (w1 m1 w2 m2 w3 m3 : K) :
    emb23 (block g (w3, m3)) * emb13 (block g (w2, m2)) * emb12 (block g (w1, m1)) =
      !![w1 * m1 * (1 - g * m1) * (w2 * m2 * (1 - g * m2)),
          w2 * m2 * (1 - g * m2) * (w1 * m1), w2 * m2;
        w3 * m3 * (1 - g * m3) * (w1 * (1 - g * m1)) +
            w3 * m3 * (w2 * (1 - g * m2)) * (w1 * m1 * (1 - g * m1)),
          w3 * m3 * (w2 * (1 - g * m2)) * (w1 * m1), 0;
        w3 * (1 - g * m3) * (w1 * (1 - g * m1)), 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- The original local equation says that the two triple products have the same six entries in
positions `(1,1), (1,2), (1,3), (2,1), (2,2), (3,1)`; the other three entries vanish on both
sides. -/
theorem localEquation_iff (q q' : Triple (Label K)) :
    LocalEquation (block g) q q' ↔ forward g q' = reverse g q := by
  obtain ⟨⟨w1, m1⟩, ⟨w2, m2⟩, ⟨w3, m3⟩⟩ := q
  obtain ⟨⟨u1, n1⟩, ⟨u2, n2⟩, ⟨u3, n3⟩⟩ := q'
  rw [LocalEquation, forward_product, reverse_product]
  simp only [forward, reverse, Entries.mk.injEq]
  constructor
  · intro h
    exact ⟨congrFun (congrFun h 0) 0, congrFun (congrFun h 0) 1, congrFun (congrFun h 0) 2,
      congrFun (congrFun h 1) 0, congrFun (congrFun h 1) 1, congrFun (congrFun h 2) 0⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    rw [h1, h2, h3, h4, h5, h6]

variable {g}

/-- On the principal open set of the guard, `solve g` is a right inverse of `forward g`. -/
theorem forward_solve (hg : g ≠ 0) {M : Entries K} (hM : M.guard g ≠ 0) :
    forward g (solve g M) = M := by
  simp only [Entries.guard, mul_ne_zero_iff] at hM
  obtain ⟨⟨⟨⟨⟨⟨h11, h21⟩, hP⟩, hS⟩, hT⟩, hW⟩, ⟨h13, h22⟩, h31⟩ := hM
  have hP' : M.P g = M.e21 - g * M.e11 := rfl
  have hS' : M.S = M.e12 * M.e21 - M.e11 * M.e22 := rfl
  have hT' : M.T = M.e13 * M.e21 - M.S := rfl
  have hW' : M.W g = M.P g * M.S * M.e13 * M.e31 + M.e11 * M.e22 * M.T := rfl
  -- the factors `1 - g m` of the three output blocks
  have hn1 : 1 - g * (M.e11 / M.e21) = M.P g / M.e21 := by
    rw [hP']
    field_simp
  have hn2 : 1 - g * (M.e11 * M.e22 * M.T / (g * M.W g)) =
      M.P g * M.S * M.e13 * M.e31 / M.W g := by
    field_simp
    rw [hW']
    ring
  have hn3 : 1 - g * (M.T / (g * M.e13 * M.e21)) = M.S / (M.e13 * M.e21) := by
    field_simp
    rw [hT']
    ring
  refine Entries.ext ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [solve, forward]
    rw [hn1, hn2]
    field_simp
  · simp only [solve, forward]
    rw [hn1, hn3]
    field_simp
    rw [hS']
    ring
  · simp only [solve, forward]
    field_simp
  · simp only [solve, forward]
    rw [hn1, hn2]
    field_simp
  · simp only [solve, forward]
    rw [hn1, hn3]
    field_simp
  · simp only [solve, forward]
    rw [hn2]
    field_simp

/-- On the principal open set of the guard, `solve g` is a left inverse of `forward g`.
The triple `q'` is arbitrary: no invertibility of its blocks is assumed. -/
theorem solve_forward (hg : g ≠ 0) (q' : Triple (Label K)) (h : (forward g q').guard g ≠ 0) :
    solve g (forward g q') = q' := by
  obtain ⟨⟨w1, m1⟩, ⟨w2, m2⟩, ⟨w3, m3⟩⟩ := q'
  generalize hM : forward g ((w1, m1), (w2, m2), (w3, m3)) = M at h
  have e11 : M.e11 = w1 * m1 * (1 - g * m1) * (w2 * m2 * (1 - g * m2)) := by rw [← hM]; rfl
  have e13 : M.e13 = w1 * m1 * (w3 * m3) := by rw [← hM]; rfl
  have e21 : M.e21 = w1 * (1 - g * m1) * (w2 * m2 * (1 - g * m2)) := by rw [← hM]; rfl
  have e22 : M.e22 = w1 * (1 - g * m1) * (w2 * m2) * (w3 * (1 - g * m3)) := by rw [← hM]; rfl
  have e31 : M.e31 = w2 * (1 - g * m2) := by rw [← hM]; rfl
  have eP : M.P g = w1 * (1 - g * m1) ^ 2 * (w2 * m2 * (1 - g * m2)) := by
    rw [← hM]
    simp only [Entries.P, forward]
    ring
  have eS : M.S = w1 ^ 2 * m1 * (1 - g * m1) * (w2 * m2 * (1 - g * m2)) *
      (w3 * m3 * (1 - g * m3)) := by
    rw [← hM]
    simp only [Entries.S, forward]
    ring
  have eT : M.T = g * w1 ^ 2 * m1 * (1 - g * m1) * (w2 * m2 * (1 - g * m2)) * (w3 * m3 ^ 2) := by
    rw [← hM]
    simp only [Entries.T, Entries.S, forward]
    ring
  have eW : M.W g = w1 ^ 4 * m1 ^ 2 * (1 - g * m1) ^ 3 * (w2 ^ 3 * m2 ^ 2 * (1 - g * m2) ^ 2) *
      (w3 ^ 2 * m3 ^ 2 * (1 - g * m3)) := by
    rw [Entries.W, eP, eS, eT, e11, e13, e22, e31]
    ring
  simp only [Entries.guard, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨h11, h21⟩, hP⟩, hS⟩, hT⟩, hW⟩, ⟨h13, h22⟩, h31⟩ := h
  simp only [solve, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hP h11) h22) h31)
      hT)).mpr ?_
    rw [e21, eW, eP, e11, e22, e31, eT]
    ring
  · refine (div_eq_iff h21).mpr ?_
    rw [e11, e21]
    ring
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero hP hS) h13)).mpr ?_
    rw [eW, eP, eS, e13]
    ring
  · refine (div_eq_iff (mul_ne_zero hg hW)).mpr ?_
    rw [e11, e22, eT, eW]
    ring
  · refine (div_eq_iff hW).mpr ?_
    rw [e13, e22, e31, eP, eW]
    ring
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero hg h13) h21)).mpr ?_
    rw [eT, e13, e21]
    ring

/-- On the principal open set of `rguard`, `solveRev g` is a right inverse of `reverse g`. -/
theorem reverse_solveRev (hg : g ≠ 0) {M : Entries K} (hM : M.rguard g ≠ 0) :
    reverse g (solveRev g M) = M := by
  simp only [Entries.rguard, mul_ne_zero_iff] at hM
  obtain ⟨⟨⟨⟨⟨⟨h11, h12⟩, hQ⟩, hK⟩, hL⟩, hV⟩, ⟨h13, h22⟩, h31⟩ := hM
  have hQ' : M.Q = M.e12 - M.e11 := rfl
  have hK' : M.Kq = M.e12 * M.e21 - M.e11 * M.e22 := rfl
  have hL' : M.L g = M.e12 * M.e31 - g * M.Kq := rfl
  have hV' : M.V g = M.e11 * M.e22 * M.L g + M.e13 * M.e31 * M.Kq * M.Q := rfl
  -- the factors `1 - g m` of the three input blocks
  have hn1 : 1 - g * (M.Q / (g * M.e12)) = M.e11 / M.e12 := by
    field_simp
    rw [hQ']
    ring
  have hn2 : 1 - g * (M.e13 * M.e31 * M.Kq * M.Q / (g * M.V g)) =
      M.e11 * M.e22 * M.L g / M.V g := by
    field_simp
    rw [hV']
    ring
  have hn3 : 1 - g * (M.Kq / (M.e12 * M.e31)) = M.L g / (M.e12 * M.e31) := by
    rw [hL']
    field_simp
  refine Entries.ext ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [solveRev, reverse]
    rw [hn1, hn2]
    field_simp
  · simp only [solveRev, reverse]
    rw [hn2]
    field_simp
  · simp only [solveRev, reverse]
    field_simp
  · simp only [solveRev, reverse]
    rw [hn1, hn2, hn3]
    field_simp
    rw [hK']
    ring
  · simp only [solveRev, reverse]
    rw [hn2]
    field_simp
  · simp only [solveRev, reverse]
    rw [hn1, hn3]
    field_simp

/-- On the principal open set of `rguard`, `solveRev g` is a left inverse of `reverse g`. -/
theorem solveRev_reverse (hg : g ≠ 0) (q : Triple (Label K)) (h : (reverse g q).rguard g ≠ 0) :
    solveRev g (reverse g q) = q := by
  obtain ⟨⟨w1, m1⟩, ⟨w2, m2⟩, ⟨w3, m3⟩⟩ := q
  generalize hM : reverse g ((w1, m1), (w2, m2), (w3, m3)) = M at h
  have e11 : M.e11 = w1 * m1 * (1 - g * m1) * (w2 * m2 * (1 - g * m2)) := by rw [← hM]; rfl
  have e12 : M.e12 = w2 * m2 * (1 - g * m2) * (w1 * m1) := by rw [← hM]; rfl
  have e13 : M.e13 = w2 * m2 := by rw [← hM]; rfl
  have e22 : M.e22 = w3 * m3 * (w2 * (1 - g * m2)) * (w1 * m1) := by rw [← hM]; rfl
  have e31 : M.e31 = w3 * (1 - g * m3) * (w1 * (1 - g * m1)) := by rw [← hM]; rfl
  have eQ : M.Q = g * w1 * m1 ^ 2 * (w2 * m2 * (1 - g * m2)) := by
    rw [← hM]
    simp only [Entries.Q, reverse]
    ring
  have eK : M.Kq = w1 ^ 2 * m1 * (1 - g * m1) * (w2 * m2 * (1 - g * m2)) *
      (w3 * m3 * (1 - g * m3)) := by
    rw [← hM]
    simp only [Entries.Kq, reverse]
    ring
  have eL : M.L g = w1 ^ 2 * m1 * (1 - g * m1) * (w2 * m2 * (1 - g * m2)) *
      (w3 * (1 - g * m3) ^ 2) := by
    rw [Entries.L, eK, e12, e31]
    ring
  have eV : M.V g = w1 ^ 4 * m1 ^ 3 * (1 - g * m1) ^ 2 * (w2 ^ 3 * m2 ^ 2 * (1 - g * m2) ^ 2) *
      (w3 ^ 2 * m3 * (1 - g * m3) ^ 2) := by
    rw [Entries.V, eL, eK, eQ, e11, e13, e22, e31]
    ring
  simp only [Entries.rguard, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨h11, h12⟩, hQ⟩, hK⟩, hL⟩, hV⟩, ⟨h13, h22⟩, h31⟩ := h
  simp only [solveRev, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hQ h11) h13) h22)
      hL)).mpr ?_
    rw [e12, eV, eQ, e11, e13, e22, eL]
    ring
  · refine (div_eq_iff (mul_ne_zero hg h12)).mpr ?_
    rw [eQ, e12]
    ring
  · refine (div_eq_iff (mul_ne_zero (mul_ne_zero hK hQ) h31)).mpr ?_
    rw [eV, eK, eQ, e31]
    ring
  · refine (div_eq_iff (mul_ne_zero hg hV)).mpr ?_
    rw [e13, e31, eK, eQ, eV]
    ring
  · refine (div_eq_iff (mul_ne_zero hg hV)).mpr ?_
    rw [e13, e22, e31, eQ, eV]
    ring
  · refine (div_eq_iff (mul_ne_zero h12 h31)).mpr ?_
    rw [eK, e12, e31]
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

end IntegrableSystems.Simplex.GaugeClass8.DMT
