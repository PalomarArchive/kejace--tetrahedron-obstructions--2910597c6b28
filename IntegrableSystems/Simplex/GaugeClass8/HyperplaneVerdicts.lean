module

public import IntegrableSystems.Simplex.GaugeClass8.DTAllG
public import IntegrableSystems.Simplex.GaugeClass8.DMTAllG
public import IntegrableSystems.Simplex.GaugeClass8.BSAllG
public import IntegrableSystems.Simplex.GaugeClass8.BRAllG
public import IntegrableSystems.Simplex.GaugeClass8.DQAllG
public import IntegrableSystems.Simplex.GaugeClass8.BQAllG
public import IntegrableSystems.Simplex.GaugeClass7.TriCounterexample

/-!
# The six hyperplane families: birationality and the tetrahedron equation

Inside the coordinate hyperplanes of `GL₂`, every birational irreducible label surface is, up to
transposition, `J`-conjugation, `X ↦ J X⁻¹ J` and the scalings of the local equation, a member of
one of six families (paper proof with a computer-assisted enumeration of Newton polytopes,
`docs/conjectures/s-rigid-hyperplanes.md` §3; uses tropical intersection theory, not
formalized). This module packages the kernel verdict on these families, each in a polynomial
chart of its surface (label variety `𝔸²`):

| family | surface | chart | parameters |
|---|---|---|---|
| dT | `a = b + g c` | `(b, c)` | `g ≠ 0` |
| dmT | `a (c + g b) = b c` | `(w, m)` | `g ≠ 0` |
| dQ | `a (1 + e c) = c (1 + g b)` | `(w, n)` | `g, e ≠ 0` |
| bQ | `a d = d + g c + e c d` | `(t, d)` | `g, e ≠ 0` |
| bS | `a d + c d + g c² = 0` | `(t, d)` | `g ≠ 0` |
| bR | `g c² + a d + a c = 0` | `(w, m)` | `g ≠ 0` |

* every member is birational: generic inputs have exactly one output (`localMap`) and generic
  outputs exactly one input (`invMap`);
* every member fails the tetrahedron equation at a generic state, except bQ on the curve
  `e = −1 − g`, which is `X_g` (`GaugeClass7`), where the equation holds.

`hyperplane_verdicts` states all of this in one theorem. Together with the column-direction
theorem (paper) and the polytope classification (paper), it gives the surface classification of
`docs/conjectures/s-rigid-surface-theorem.md`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass8

open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic
open IntegrableSystems.Simplex.TGL2BirSurface (coordTriple coordState)

variable {K : Type*} [Field K]

/-- A family `B` on labels `K × K` is birational with local map `R` and inverse `R'`: for a generic
input the local equation has exactly the output `R`, for a generic output exactly the input `R'`. -/
def Birational (B : K × K → Matrix (Fin 2) (Fin 2) K) (R R' : Triple (K × K) → Triple (K × K)) :
    Prop :=
  (Generically fun x : Fin 3 × Fin 2 → K ↦
    ∀ q', LocalEquation B (coordTriple x) q' ↔ q' = R (coordTriple x)) ∧
  (Generically fun x : Fin 3 × Fin 2 → K ↦
    ∀ q, LocalEquation B q (coordTriple x) ↔ q = R' (coordTriple x))

/-- The local map `R` does not satisfy the tetrahedron equation at a generic state. -/
def TEFails (R : Triple (K × K) → Triple (K × K)) : Prop :=
  ¬ Generically fun x : Fin 6 × Fin 2 → K ↦ leftPath R (coordState x) = rightPath R (coordState x)

variable [CharZero K]

/-- **The hyperplane families.** Over every field of characteristic zero: every member of the six
families with admissible parameters is birational, and fails the tetrahedron equation generically,
except bQ with `g + e + 1 = 0`; that member is `X_g`, whose polynomial family satisfies the
tetrahedron equation generically for `g ≠ 0, −1` (`GaugeClass7.Tri`). -/
theorem hyperplane_verdicts :
    (∀ g : K, g ≠ 0 → Birational (DT.block g) (DT.localMap g) (DT.invMap g) ∧
      TEFails (DT.localMap g)) ∧
    (∀ g : K, g ≠ 0 → Birational (DMT.block g) (DMT.localMap g) (DMT.invMap g) ∧
      TEFails (DMT.localMap g)) ∧
    (∀ g : K, g ≠ 0 → Birational (BS.block g) (BS.localMap g) (BS.invMap g) ∧
      TEFails (BS.localMap g)) ∧
    (∀ g : K, g ≠ 0 → Birational (BR.block g) (BR.localMap g) (BR.invMap g) ∧
      TEFails (BR.localMap g)) ∧
    (∀ g e : K, g ≠ 0 → e ≠ 0 →
      Birational (DQ.block g e) (DQ.localMap g e) (DQ.invMap g e) ∧ TEFails (DQ.localMap g e)) ∧
    (∀ g e : K, g ≠ 0 → e ≠ 0 →
      Birational (BQ.block g e) (BQ.localMap g e) (BQ.invMap g e) ∧
        (g + e + 1 ≠ 0 → TEFails (BQ.localMap g e))) ∧
    (∀ g : K, g ≠ 0 → 1 + g ≠ 0 →
      Generically fun x : Fin 6 × Fin 2 → K ↦
        leftPath (GaugeClass7.Tri.polyMap g) (stateOf x) =
          rightPath (GaugeClass7.Tri.polyMap g) (stateOf x)) := by
  refine ⟨fun g hg ↦ ⟨⟨?_, ?_⟩, DT.not_generically_tetrahedron_all hg⟩,
    fun g hg ↦ ⟨⟨?_, ?_⟩, DMT.not_generically_tetrahedron_all hg⟩,
    fun g hg ↦ ⟨⟨?_, ?_⟩, BS.not_generically_tetrahedron_all hg⟩,
    fun g hg ↦ ⟨⟨?_, ?_⟩, BR.not_generically_tetrahedron_all hg⟩,
    fun g e hg he ↦ ⟨⟨?_, ?_⟩, DQ.not_generically_tetrahedron_all hg he⟩,
    fun g e hg he ↦ ⟨⟨?_, ?_⟩, fun hge ↦ BQ.not_generically_tetrahedron_all hg he hge⟩,
    fun g hg hg1 ↦ (GaugeClass7.Tri.sRigid_counterexample g hg hg1).2.2.2.1⟩
  · exact (DT.generically_local_iff hg).mono fun _ h ↦ h.2.1
  · exact (DT.generically_inverse_local_iff hg).mono fun _ h ↦ h.2.1
  · exact (DMT.generically_local_iff hg).mono fun _ h ↦ h.2.1
  · exact (DMT.generically_inverse_local_iff hg).mono fun _ h ↦ h.2.1
  · exact (BS.generically_local_iff hg).mono fun _ h ↦ h.2.1
  · exact (BS.generically_inverse_local_iff hg).mono fun _ h ↦ h.2.1
  · exact (BR.generically_local_iff hg).mono fun _ h ↦ h.2.1
  · exact (BR.generically_inverse_local_iff hg).mono fun _ h ↦ h.2.1
  · exact (DQ.generically_local_iff hg he).mono fun _ h ↦ h.2.1
  · exact (DQ.generically_inverse_local_iff hg he).mono fun _ h ↦ h.2.1
  · exact (BQ.generically_local_iff hg he).mono fun _ h ↦ h.2.1
  · exact (BQ.generically_inverse_local_iff hg he).mono fun _ h ↦ h.2.1

end IntegrableSystems.Simplex.GaugeClass8
