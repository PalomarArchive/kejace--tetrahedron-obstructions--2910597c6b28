module

public import IntegrableSystems.Simplex.TGL2CharZero.Counterexample

/-!
# The formal-series T-GL2 counterexample is uniquely solvable in both directions

`TGL2CharZero` proves that the block `[[1 + t a, t b], [t c, 1 + 2 t a]]` over `Frac(k⟦t⟧)`,
with labels `(a, b, c) ∈ (k⟦t⟧)³`, has exactly one output of the original local equation for
every input (`TGL2CharZero.local_iff`) and fails the tetrahedron equation. The atlas recorded
as unchecked whether its local map is invertible.

It is. The difference of the two triple products has the same linear part `linear` for the
input and for the output (`TGL2CharZero.products_sub`), so the local equation for a given
output `p` is also a formal contraction in the input `q`:

    q = p - t · inverseLinear(quadraticReverse q - quadraticForward p
                                + t (cubicReverse q - cubicForward p)).

* `forward_eq_backward_iff_rev`: the local equation says that `q` is a fixed point of
  `revStep p`, a map that gains one `t`-adic degree per application.
* `inverse_local_iff`: for every output `p` in the full carrier `(k⟦t⟧)³` and every candidate
  input `q`, the local equation holds if and only if `q = invMap p`.
* `field_inverse_local_iff`: the same over the field `Frac(k⟦t⟧)` of the counterexample.
* `map_bijective`, `invMap_map`, `map_invMap`: the local map is a bijection of `((k⟦t⟧)³)³`
  with inverse `invMap`.
* `twoSided_counterexample`: the formal family has a total two-sided local iff, invertible
  blocks, and two different tetrahedron paths.

Only `6 ≠ 0` in `k` is used. These statements concern the formal-series carrier; the
polynomial analogue `[[1 + a, b], [c, 1 + 2 a]]` on affine 3-space has generic local degree two
in each direction (computational evidence only, `scripts/cas/tgl2_birational/`).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TGL2Birational.Formal

open Matrix PowerSeries
open IntegrableSystems.Simplex.TrackT.FormalSeriesFixedPoint
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2CharZero

variable {k : Type*} [Field k]

/-- The input-side contraction for a fixed output `p`. -/
def revStep (p q : Parameters k) : Parameters k := fun i ↦ p i + X * -(nonlinear q p i)

theorem revStep_raisesPrefix (p : Parameters k) : RaisesPrefix (revStep p) :=
  raisesPrefix_X_mul p (fun q i ↦ -(nonlinear q p i))
    (fun n u v h i ↦ CoeffEq.neg (nonlinear_input_preservesPrefix p n u v h i))

/-- The unique formal input for the output `p`. -/
def invLift (p : Parameters k) : Parameters k := fixedPoint (revStep p)

theorem revStep_eq (p q : Parameters k) :
    revStep p q = p + (-(X : Series k)) • nonlinear q p := by
  funext i
  simp [revStep]

lemma linear_revStep [NeZero (6 : k)] (p q : Parameters k) :
    linear (revStep p q) = linear p - (X : Series k) •
      (quadraticReverse q - quadraticForward p +
        (X : Series k) • (cubicReverse q - cubicForward p)) := by
  rw [revStep_eq, linear_add_smul, nonlinear, linear_inverseLinear, neg_smul, ← sub_eq_add_neg]

/-- The original local equation for a given output is exactly the fixed-point equation of the
input-side contraction. -/
theorem forward_eq_backward_iff_rev [NeZero (6 : k)] (q p : Parameters k) :
    forward p = backward q ↔ revStep p q = q := by
  have hd : forward p - backward q = (X : Series k) • (linear (revStep p q) - linear q) := by
    rw [products_sub, linear_revStep]
    congr 1
    abel
  rw [← sub_eq_zero, hd]
  constructor
  · intro h
    apply linear_injective
    apply Matrix.ext
    intro i j
    have he : X * (linear (revStep p q) i j - linear q i j) = 0 :=
      congrFun (congrFun h i) j
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left X_ne_zero)
  · intro h
    simp [h]

/-- The map on triples of formal-series labels that recovers the input from the output. -/
def invMap (p : Triple (BlockParameters k)) : Triple (BlockParameters k) :=
  unpack (invLift (pack p))

/-- Literal global uniqueness of the input over the power-series ring: for every output `p`
and every candidate input `q` in the full carrier. -/
theorem inverse_local_iff [NeZero (6 : k)] (q p : Triple (BlockParameters k)) :
    LocalEquation block q p ↔ q = invMap p := by
  rw [localEquation_packed, forward_eq_backward_iff_rev]
  constructor
  · intro h
    simpa only [unpack_pack, invMap, invLift] using
      congrArg unpack (fixedPoint_unique (revStep (pack p)) (revStep_raisesPrefix _) _ h)
  · rintro rfl
    simpa only [invMap, invLift, pack_unpack] using
      fixedPoint_eq (revStep (pack p)) (revStep_raisesPrefix _)

/-- The same over the coefficient field `Frac(k⟦t⟧)` of the counterexample. -/
theorem field_inverse_local_iff [NeZero (6 : k)] (q p : Triple (BlockParameters k)) :
    LocalEquation fieldBlock q p ↔ q = invMap p :=
  (field_localEquation_iff q p).trans (inverse_local_iff q p)

theorem invMap_map [NeZero (6 : k)] (q : Triple (BlockParameters k)) : invMap (map q) = q :=
  ((inverse_local_iff q (map q)).mp ((local_iff q (map q)).mpr rfl)).symm

theorem map_invMap [NeZero (6 : k)] (p : Triple (BlockParameters k)) : map (invMap p) = p :=
  ((local_iff (invMap p) p).mp ((inverse_local_iff (invMap p) p).mpr rfl)).symm

/-- The local map of the formal-series counterexample is a bijection of triples. -/
theorem map_bijective [NeZero (6 : k)] : Function.Bijective (map (k := k)) :=
  ⟨Function.LeftInverse.injective invMap_map, Function.RightInverse.surjective map_invMap⟩

variable (k) in
/-- The formal-series T-GL2 counterexample is two-sided: for every field `k` with `6 ≠ 0`,
the blocks over `Frac(k⟦t⟧)` are invertible, every input has exactly one output and every
output exactly one input among all candidates in `(k⟦t⟧)³`, and the two tetrahedron paths of an
explicit state differ. -/
theorem twoSided_counterexample [NeZero (6 : k)] :
    (∀ x : BlockParameters k, (fieldBlock x).det ≠ 0) ∧
    (∀ q p : Triple (BlockParameters k), LocalEquation fieldBlock q p ↔ p = map q) ∧
    (∀ q p : Triple (BlockParameters k), LocalEquation fieldBlock q p ↔ q = invMap p) ∧
    leftPath map (witness k) ≠ rightPath map (witness k) :=
  ⟨fieldBlock_det_ne_zero, field_local_iff, field_inverse_local_iff, leftPath_ne_rightPath k⟩

end IntegrableSystems.Simplex.TGL2Birational.Formal
