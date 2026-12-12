module

public import IntegrableSystems.Simplex.TGL2Birational.Family
public import IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3
public import IntegrableSystems.Simplex.GaugeFourSimplex.Suspension

/-!
# A shared `3 × 3` family whose local tetrahedron equation is birational

The label variety is `X = K³` with coordinates `(b, c, d)`, and the shared block is

    B(b, c, d) = [[b + c, b, 0], [c, d, 0], [0, 0, 1]],

the hyperplane block `[[b + c, b], [c, d]]` of `TGL2Birational/Family.lean` with a constant
`1` added on the third line. It lies in the shape `A` of Chirkov–Konstantinou-Rizos
(arXiv:2403.17070, eq. (8)), with the last entry fixed to `1`. Its determinant is
`(b + c) d - b c`.

The local equation is the local Zamolodchikov tetrahedron equation (op. cit., eq. (5);
`TrackT.LocalTetrahedron3x3.LocalEquation`)

    B₁₂₃(u) B₁₄₅(v) B₂₄₆(w) B₃₅₆(r) = B₃₅₆(t) B₂₄₆(z) B₁₄₅(y) B₁₂₃(x)

in `6 × 6` matrices, input `(x, y, z, t)` and output `(u, v, w, r)`. The six coordinates are
the edges `ab, ac, bc, ad, bd, cd` of a tetrahedron `abcd`, and `B₁₂₃, B₁₄₅, B₂₄₆, B₃₅₆` sit on
the faces `abc, abd, acd, bcd`. With this order of inputs and outputs it is the local relation
`FourSimplex.Refactorization.LocalRefactorization` on each support of the functional 4-simplex
equation (`FourSimplex.lean`), the support listed in increasing order.

For this family both sides are block diagonal: on the edges `ab, ac, ad` at the vertex `a`
they are the two sides of the original `3 × 3` local Yang–Baxter equation of the hyperplane
family, and on the edges `bc, bd, cd` they are `B(r)` and `B(t)`. Hence (`localEquation_iff`)

    local tetrahedron equation ⟺ forward (u, v, w) = reverse (x, y, z)  ∧  r = t,

and the local map is the suspension `(x, y, z, t) ↦ (localMap (x, y, z), t)` of the
birational tetrahedron-type map of `TGL2Birational`:

* `local_iff`: on `Domain`, a candidate output solves the local equation iff it is `localMap`;
* `inverse_local_iff`: on `InvDomain`, a candidate input solves it iff it is `invMap`;
* determinant lemmas: on these domains all eight blocks are invertible.

The 4-simplex equation is treated in `Witness.lean`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeFourSimplex

open Matrix
open IntegrableSystems.Simplex.TGL2Birational (Label Entries forward reverse blockDet block)
open IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3 (emb123 emb145 emb246 emb356)

variable {K : Type*} [Field K]

/-- The local tetrahedron equation for a block family `L`, in quadruple form: input
`q = (x, y, z, t)` and output `q' = (u, v, w, r)`. -/
def LocalEquation4 {X : Type*} (L : X → Matrix (Fin 3) (Fin 3) K) (q q' : Quadruple X) :
    Prop :=
  TrackT.LocalTetrahedron3x3.LocalEquation L q.1 q.2.1 q.2.2.1 q.2.2.2 q'.1 q'.2.1 q'.2.2.1
    q'.2.2.2

/-- The block `[[b + c, b, 0], [c, d, 0], [0, 0, 1]]`. -/
def block3 (l : Label K) : Matrix (Fin 3) (Fin 3) K :=
  !![l.1 + l.2.1, l.1, 0; l.2.1, l.2.2, 0; 0, 0, 1]

theorem block3_det (l : Label K) : (block3 l).det = blockDet l := by
  simp [block3, Matrix.det_fin_three, blockDet]

/-- The output side of the local equation: `forward (u, v, w)` on the edges `ab, ac, ad`
(coordinates `0, 1, 3`) and `block r` on the edges `bc, bd` (coordinates `2, 4`). -/
private theorem output_product (u v w r : Label K) :
    emb123 (block3 u) * emb145 (block3 v) * emb246 (block3 w) * emb356 (block3 r) =
      !![(forward (u, v, w)).m11, (forward (u, v, w)).m12, 0, (forward (u, v, w)).m13, 0, 0;
        (forward (u, v, w)).m21, (forward (u, v, w)).m22, 0, (forward (u, v, w)).m23, 0, 0;
        0, 0, r.1 + r.2.1, 0, r.1, 0;
        (forward (u, v, w)).m31, (forward (u, v, w)).m32, 0, (forward (u, v, w)).m33, 0, 0;
        0, 0, r.2.1, 0, r.2.2, 0;
        0, 0, 0, 0, 0, 1] := by
  obtain ⟨b1, c1, d1⟩ := u
  obtain ⟨b2, c2, d2⟩ := v
  obtain ⟨b3, c3, d3⟩ := w
  obtain ⟨b4, c4, d4⟩ := r
  have h1 : emb123 (block3 (b1, c1, d1)) * emb145 (block3 (b2, c2, d2)) =
      !![(b1 + c1) * (b2 + c2), b1, 0, (b1 + c1) * b2, 0, 0;
        c1 * (b2 + c2), d1, 0, c1 * b2, 0, 0;
        0, 0, 1, 0, 0, 0;
        c2, 0, 0, d2, 0, 0;
        0, 0, 0, 0, 1, 0;
        0, 0, 0, 0, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [emb123, emb145, block3, Matrix.mul_apply, Fin.sum_univ_succ]
  have h2 : !![(b1 + c1) * (b2 + c2), b1, 0, (b1 + c1) * b2, 0, 0;
        c1 * (b2 + c2), d1, 0, c1 * b2, 0, 0;
        0, 0, 1, 0, 0, 0;
        c2, 0, 0, d2, 0, 0;
        0, 0, 0, 0, 1, 0;
        0, 0, 0, 0, 0, (1 : K)] * emb246 (block3 (b3, c3, d3)) =
      !![(b1 + c1) * (b2 + c2), b1 * (b3 + c3) + (b1 + c1) * b2 * c3, 0,
          b1 * b3 + (b1 + c1) * b2 * d3, 0, 0;
        c1 * (b2 + c2), d1 * (b3 + c3) + c1 * b2 * c3, 0, d1 * b3 + c1 * b2 * d3, 0, 0;
        0, 0, 1, 0, 0, 0;
        c2, d2 * c3, 0, d2 * d3, 0, 0;
        0, 0, 0, 0, 1, 0;
        0, 0, 0, 0, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [emb246, block3, Matrix.mul_apply, Fin.sum_univ_succ]
  rw [h1, h2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [emb356, block3, forward, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The input side of the local equation: `reverse (x, y, z)` on the edges `ab, ac, ad` and
`block t` on the edges `bc, bd`. -/
private theorem input_product (x y z t : Label K) :
    emb356 (block3 t) * emb246 (block3 z) * emb145 (block3 y) * emb123 (block3 x) =
      !![(reverse (x, y, z)).m11, (reverse (x, y, z)).m12, 0, (reverse (x, y, z)).m13, 0, 0;
        (reverse (x, y, z)).m21, (reverse (x, y, z)).m22, 0, (reverse (x, y, z)).m23, 0, 0;
        0, 0, t.1 + t.2.1, 0, t.1, 0;
        (reverse (x, y, z)).m31, (reverse (x, y, z)).m32, 0, (reverse (x, y, z)).m33, 0, 0;
        0, 0, t.2.1, 0, t.2.2, 0;
        0, 0, 0, 0, 0, 1] := by
  obtain ⟨b1, c1, d1⟩ := x
  obtain ⟨b2, c2, d2⟩ := y
  obtain ⟨b3, c3, d3⟩ := z
  obtain ⟨b4, c4, d4⟩ := t
  have h1 : emb356 (block3 (b4, c4, d4)) * emb246 (block3 (b3, c3, d3)) =
      !![1, 0, 0, 0, 0, 0;
        0, b3 + c3, 0, b3, 0, 0;
        0, 0, b4 + c4, 0, b4, 0;
        0, c3, 0, d3, 0, 0;
        0, 0, c4, 0, d4, 0;
        0, 0, 0, 0, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [emb356, emb246, block3, Matrix.mul_apply, Fin.sum_univ_succ]
  have h2 : !![1, 0, 0, 0, 0, 0;
        0, b3 + c3, 0, b3, 0, 0;
        0, 0, b4 + c4, 0, b4, 0;
        0, c3, 0, d3, 0, 0;
        0, 0, c4, 0, d4, 0;
        0, 0, 0, 0, 0, (1 : K)] * emb145 (block3 (b2, c2, d2)) =
      !![b2 + c2, 0, 0, b2, 0, 0;
        c2 * b3, b3 + c3, 0, d2 * b3, 0, 0;
        0, 0, b4 + c4, 0, b4, 0;
        c2 * d3, c3, 0, d2 * d3, 0, 0;
        0, 0, c4, 0, d4, 0;
        0, 0, 0, 0, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [emb145, block3, Matrix.mul_apply, Fin.sum_univ_succ,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring
  rw [h1, h2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [emb123, block3, reverse, Matrix.mul_apply, Fin.sum_univ_succ,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring

/-- **The local tetrahedron equation of the family splits.** It holds exactly when the first
three labels satisfy the original `3 × 3` local Yang–Baxter equation of the hyperplane family
(`forward (u, v, w) = reverse (x, y, z)`, see `TGL2Birational.localEquation_iff`) and the
fourth output label equals the fourth input label. -/
theorem localEquation_iff (q q' : Quadruple (Label K)) :
    LocalEquation4 block3 q q' ↔
      forward (q'.1, q'.2.1, q'.2.2.1) = reverse (q.1, q.2.1, q.2.2.1) ∧ q'.2.2.2 = q.2.2.2 := by
  obtain ⟨x, y, z, ⟨b4, c4, d4⟩⟩ := q
  obtain ⟨u, v, w, ⟨e4, f4, g4⟩⟩ := q'
  simp only [LocalEquation4, TrackT.LocalTetrahedron3x3.LocalEquation, output_product,
    input_product]
  constructor
  · intro h
    have e := fun i j ↦ congrFun (congrFun h i) j
    have h11 := e 0 0
    have h12 := e 0 1
    have h13 := e 0 3
    have h21 := e 1 0
    have h22 := e 1 1
    have h23 := e 1 3
    have h31 := e 3 0
    have h32 := e 3 1
    have h33 := e 3 3
    have hb := e 2 4
    have hc := e 4 2
    have hd := e 4 4
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.empty_val',
      Matrix.cons_val_fin_one] at h11 h12 h13 h21 h22 h23 h31 h32 h33 hb hc hd
    refine ⟨?_, ?_⟩
    · ext <;> assumption
    · simp only [Prod.mk.injEq]
      exact ⟨hb, hc, hd⟩
  · rintro ⟨h, he⟩
    rw [h]
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rfl

/-- The local map: the birational tetrahedron-type map of the hyperplane family on the first
three labels, and the identity on the fourth. -/
def localMap : Quadruple (Label K) → Quadruple (Label K) := suspend TGL2Birational.localMap

/-- The inverse local map. -/
def invMap : Quadruple (Label K) → Quadruple (Label K) := suspend TGL2Birational.invMap

/-- The domain of the local map: the first three labels lie in the domain of the
three-label local map, and the fourth block is invertible. -/
def Domain : Quadruple (Label K) → Prop :=
  SuspDomain TGL2Birational.Domain fun l ↦ blockDet l ≠ 0

/-- The domain of the inverse local map. -/
def InvDomain : Quadruple (Label K) → Prop :=
  SuspDomain TGL2Birational.InvDomain fun l ↦ blockDet l ≠ 0

/-- **Unique output.** For every input in `Domain`, a candidate output `q' ∈ X⁴` solves the
local tetrahedron equation if and only if it equals `localMap q`. -/
theorem local_iff (q : Quadruple (Label K)) (hq : Domain q) (q' : Quadruple (Label K)) :
    LocalEquation4 block3 q q' ↔ q' = localMap q := by
  rw [localEquation_iff, localMap, eq_suspend_iff, ← TGL2Birational.localEquation_iff,
    TGL2Birational.local_iff _ hq.1]

/-- **Unique input.** For every output in `InvDomain`, a candidate input `q ∈ X⁴` solves the
local tetrahedron equation if and only if it equals `invMap q'`. -/
theorem inverse_local_iff (q' : Quadruple (Label K)) (hq' : InvDomain q')
    (q : Quadruple (Label K)) :
    LocalEquation4 block3 q q' ↔ q = invMap q' := by
  rw [localEquation_iff, invMap, eq_suspend_iff, ← TGL2Birational.localEquation_iff,
    TGL2Birational.inverse_local_iff _ hq'.1, eq_comm (a := q'.2.2.2)]

theorem localMap_spec (q : Quadruple (Label K)) (hq : Domain q) :
    LocalEquation4 block3 q (localMap q) :=
  (local_iff q hq _).mpr rfl

theorem invMap_spec (q' : Quadruple (Label K)) (hq' : InvDomain q') :
    LocalEquation4 block3 (invMap q') q' :=
  (inverse_local_iff q' hq' _).mpr rfl

/-- All four input blocks are invertible on the domain. -/
theorem det_ne_zero_of_domain (q : Quadruple (Label K)) (hq : Domain q) :
    (block3 q.1).det ≠ 0 ∧ (block3 q.2.1).det ≠ 0 ∧ (block3 q.2.2.1).det ≠ 0 ∧
      (block3 q.2.2.2).det ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := TGL2Birational.det_ne_zero_of_domain _ hq.1
  simp only [block3_det, ← TGL2Birational.block_det]
  exact ⟨h1, h2, h3, by rw [TGL2Birational.block_det]; exact hq.2⟩

/-- All four output blocks are invertible on the domain. -/
theorem localMap_det_ne_zero (q : Quadruple (Label K)) (hq : Domain q) :
    (block3 (localMap q).1).det ≠ 0 ∧ (block3 (localMap q).2.1).det ≠ 0 ∧
      (block3 (localMap q).2.2.1).det ≠ 0 ∧ (block3 (localMap q).2.2.2).det ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := TGL2Birational.localMap_det_ne_zero _ hq.1
  simp only [block3_det, ← TGL2Birational.block_det]
  exact ⟨h1, h2, h3, by rw [TGL2Birational.block_det]; exact hq.2⟩

/-- All four output blocks are invertible on the inverse domain. -/
theorem det_ne_zero_of_invDomain (q' : Quadruple (Label K)) (hq' : InvDomain q') :
    (block3 q'.1).det ≠ 0 ∧ (block3 q'.2.1).det ≠ 0 ∧ (block3 q'.2.2.1).det ≠ 0 ∧
      (block3 q'.2.2.2).det ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := TGL2Birational.det_ne_zero_of_invDomain _ hq'.1
  simp only [block3_det, ← TGL2Birational.block_det]
  exact ⟨h1, h2, h3, by rw [TGL2Birational.block_det]; exact hq'.2⟩

/-- All four input blocks are invertible on the inverse domain. -/
theorem invMap_det_ne_zero (q' : Quadruple (Label K)) (hq' : InvDomain q') :
    (block3 (invMap q').1).det ≠ 0 ∧ (block3 (invMap q').2.1).det ≠ 0 ∧
      (block3 (invMap q').2.2.1).det ≠ 0 ∧ (block3 (invMap q').2.2.2).det ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := TGL2Birational.invMap_det_ne_zero _ hq'.1
  simp only [block3_det, ← TGL2Birational.block_det]
  exact ⟨h1, h2, h3, by rw [TGL2Birational.block_det]; exact hq'.2⟩

end IntegrableSystems.Simplex.GaugeFourSimplex
