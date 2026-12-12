module

public import IntegrableSystems.Simplex.GaugeClass3.GenericRigid
public import IntegrableSystems.Simplex.GaugeClass.ThreeFactor
public import IntegrableSystems.Simplex.NSimplex.YangBaxter

/-!
# The Yang–Baxter subquotient criterion for the tetrahedron equation

A shared `2 × 2` family `A : X → M₂(K)` with local map `R` can satisfy the tetrahedron equation
without being one-sidedly rigid on `X` (e.g. the lower-triangular surface `X_g` of
`GaugeClass7/Tri*.lean`). This file formalizes the general conceptual mechanism:
**Yang–Baxter subquotient + fibre one-sided rigidity + one-star recovery**.

Suppose there is a projection `π : X → Z` and a pair map `Y : Z × Z → Z × Z` such that:

1. **Descent:** on the domain `D` of local uniqueness, slots `(2, 3)` of `R` descend along `π` to
   `Y` (`DescendsRight R D π Y`). Then on the triangle `{3, 4, 5}` (opposite vertex `0`), the left
   and right tetrahedron paths of `R` evolve `![π (s 3), π (s 4), π (s 5)]` by the two Yang–Baxter
   paths of `Y` (`leftPath_proj345`, `rightPath_proj345`).
2. **Yang–Baxter on the subquotient:** the two Yang–Baxter paths of `Y` agree at
   `![π (s 3), π (s 4), π (s 5)]` (in particular, if `NSimplex.IsYangBaxterMap Y` holds everywhere,
   or generically on the subquotient). Hence `π (leftPath R s i) = π (rightPath R s i)` for
   `i ∈ {3, 4, 5}`.
3. **Fibre left-rigidity:** fixing `π` makes the family left-rigid at the endpoint labels
   `leftPath R s i` for `i ∈ {3, 4, 5}` (`FibreLeftRigidAt A π x`). Peeling the endpoint gauge
   element `g = (p, q) ∈ Gauge6 K` on slots `5, 4, 3` kills `q 3, q 2, q 1, p 3, q 0`.
4. **One-star recovery:** with `q = 1` and `p 3 = 1`, the remaining three gauge scalars
   `p 0, p 1, p 2` form a `GaugeClass.Torus3` action on slots `(0, 1, 2)`, preserving their
   three-factor product (`GaugeClass.prod3_gauge3`). Local uniqueness at the last input of the
   right path (`rightInputs R s 3`) then forces slots `0, 1, 2` to agree too, with **no**
   rigidity on slots `0, 1, 2` assumed.

The mirror theorem (`DescendsLeft` on slots `(1, 2)`, triangle `{0, 1, 3}`, `FibreRightRigidAt`,
and one-star recovery on slots `(2, 4, 5)` via `leftInputs R s 3`) is proved symmetrically.

Both pointwise (one-state) and generic / polynomial forms (in the style of
`GaugeClass3/GenericRigid.lean`) are provided over an arbitrary field `K`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.YBSubquotient

open Matrix MvPolynomial GroupTetrahedronMaps RefactorizationPrinciple TrackT.LaxEmbeddingBridge
open GaugeClass GaugeClass2 GaugeClass3
open NSimplex (IsYangBaxterMap)
open TGL2Algebraic (Generically stateOf tripleOf evalBlock)
open TGL2BirCurveGeneric (DominantSteps generically_pathsDomain generically_rightPath
  generically_comp generically_comp_injective slotEmb slotEmb_injective)

variable {K X Z : Type*} [Field K]

/-! ### Fibre rigidity and subquotient descent -/

/-- Left rigidity along the `π`-fibre at the label `x`: a left diagonal gauge move preserving `π`
must be trivial. -/
def FibreLeftRigidAt (A : X → Matrix (Fin 2) (Fin 2) K) (π : X → Z) (x : X) : Prop :=
  ∀ (y : X) (α β : Kˣ), π y = π x → A y = dg (α : K) (β : K) * A x → α = 1 ∧ β = 1

/-- Right rigidity along the `π`-fibre at the label `x`: a right diagonal gauge move preserving `π`
must be trivial. -/
def FibreRightRigidAt (A : X → Matrix (Fin 2) (Fin 2) K) (π : X → Z) (x : X) : Prop :=
  ∀ (y : X) (α β : Kˣ), π y = π x → A y = A x * dg (α : K) (β : K) → α = 1 ∧ β = 1

/-- Slots `(2, 3)` of `R` descend along `π` to the pair map `Y` on `D`. -/
def DescendsRight (R : Triple X → Triple X) (D : Triple X → Prop) (π : X → Z)
    (Y : Z × Z → Z × Z) : Prop :=
  ∀ q, D q →
    π (R q).2.1 = (Y (π q.2.1, π q.2.2)).1 ∧ π (R q).2.2 = (Y (π q.2.1, π q.2.2)).2

/-- Slots `(1, 2)` of `R` descend along `π` to the pair map `Y` on `D`. -/
def DescendsLeft (R : Triple X → Triple X) (D : Triple X → Prop) (π : X → Z)
    (Y : Z × Z → Z × Z) : Prop :=
  ∀ q, D q →
    π (R q).1 = (Y (π q.1, π q.2.1)).1 ∧ π (R q).2.1 = (Y (π q.1, π q.2.1)).2

/-! ### Transport of tetrahedron paths to Yang–Baxter paths -/

section Transport

variable {X Z : Type*} (R : Triple X → Triple X) (D : Triple X → Prop)
  (π : X → Z) (Y : Z × Z → Z × Z)

/-- The projection of slots `(3, 4, 5)` of a tetrahedron state. -/
def proj345 (s : State X) : Fin 3 → Z := ![π (s 3), π (s 4), π (s 5)]

/-- The projection of slots `(0, 1, 3)` of a tetrahedron state. -/
def proj013 (s : State X) : Fin 3 → Z := ![π (s 0), π (s 1), π (s 3)]

/-- Left Yang–Baxter path `Y₂₃ ∘ Y₁₃ ∘ Y₁₂` on `Fin 3 → Z`. -/
def ybLeft (z : Fin 3 → Z) : Fin 3 → Z :=
  onPair Y 1 2 (onPair Y 0 2 (onPair Y 0 1 z))

/-- Right Yang–Baxter path `Y₁₂ ∘ Y₁₃ ∘ Y₂₃` on `Fin 3 → Z`. -/
def ybRight (z : Fin 3 → Z) : Fin 3 → Z :=
  onPair Y 0 1 (onPair Y 0 2 (onPair Y 1 2 z))

theorem isYangBaxterMap_iff_ybLeft_eq_ybRight :
    IsYangBaxterMap Y ↔ ∀ z : Fin 3 → Z, ybLeft Y z = ybRight Y z :=
  Iff.rfl

theorem proj345_step123 (s : State X) : proj345 π (step₁₂₃ R s) = proj345 π s := by
  funext i
  fin_cases i <;> simp [proj345, step₁₂₃, onTriple]

theorem proj345_step124 (hdesc : DescendsRight R D π Y) {s : State X}
    (hs : D (readTriple s 0 3 4)) :
    proj345 π (step₁₂₄ R s) = onPair Y 0 1 (proj345 π s) := by
  obtain ⟨h1, h2⟩ := hdesc _ hs
  simp only [readTriple] at h1 h2
  funext i
  fin_cases i <;> simp [proj345, step₁₂₄, onTriple, onPair, readPair, readTriple, h1, h2]

theorem proj345_step134 (hdesc : DescendsRight R D π Y) {s : State X}
    (hs : D (readTriple s 1 3 5)) :
    proj345 π (step₁₃₄ R s) = onPair Y 0 2 (proj345 π s) := by
  obtain ⟨h1, h2⟩ := hdesc _ hs
  simp only [readTriple] at h1 h2
  funext i
  fin_cases i <;> simp [proj345, step₁₃₄, onTriple, onPair, readPair, readTriple, h1, h2]

theorem proj345_step234 (hdesc : DescendsRight R D π Y) {s : State X}
    (hs : D (readTriple s 2 4 5)) :
    proj345 π (step₂₃₄ R s) = onPair Y 1 2 (proj345 π s) := by
  obtain ⟨h1, h2⟩ := hdesc _ hs
  simp only [readTriple] at h1 h2
  funext i
  fin_cases i <;> simp [proj345, step₂₃₄, onTriple, onPair, readPair, readTriple, h1, h2]

/-- Under `DescendsRight`, the left tetrahedron path projects on slots `(3, 4, 5)` to the left
Yang–Baxter path of `Y`. -/
theorem leftPath_proj345 (hdesc : DescendsRight R D π Y) {s : State X}
    (hs : PathsDomain R D s) :
    proj345 π (leftPath R s) = ybLeft Y (proj345 π s) := by
  have h1 : D (readTriple (step₁₂₃ R s) 0 3 4) := (hs 1).1
  have h2 : D (readTriple (step₁₂₄ R (step₁₂₃ R s)) 1 3 5) := (hs 2).1
  have h3 : D (readTriple (step₁₃₄ R (step₁₂₄ R (step₁₂₃ R s))) 2 4 5) := (hs 3).1
  simp only [leftPath, ybLeft]
  rw [proj345_step234 R D π Y hdesc h3, proj345_step134 R D π Y hdesc h2,
    proj345_step124 R D π Y hdesc h1, proj345_step123 R π]

/-- Under `DescendsRight`, the right tetrahedron path projects on slots `(3, 4, 5)` to the right
Yang–Baxter path of `Y`. -/
theorem rightPath_proj345 (hdesc : DescendsRight R D π Y) {s : State X}
    (hs : PathsDomain R D s) :
    proj345 π (rightPath R s) = ybRight Y (proj345 π s) := by
  have h0 : D (readTriple s 2 4 5) := (hs 0).2
  have h1 : D (readTriple (step₂₃₄ R s) 1 3 5) := (hs 1).2
  have h2 : D (readTriple (step₁₃₄ R (step₂₃₄ R s)) 0 3 4) := (hs 2).2
  simp only [rightPath, ybRight]
  rw [proj345_step123 R π, proj345_step124 R D π Y hdesc h2,
    proj345_step134 R D π Y hdesc h1, proj345_step234 R D π Y hdesc h0]

theorem proj013_step234 (s : State X) : proj013 π (step₂₃₄ R s) = proj013 π s := by
  funext i
  fin_cases i <;> simp [proj013, step₂₃₄, onTriple]

theorem proj013_step123 (hdesc : DescendsLeft R D π Y) {s : State X}
    (hs : D (readTriple s 0 1 2)) :
    proj013 π (step₁₂₃ R s) = onPair Y 0 1 (proj013 π s) := by
  obtain ⟨h1, h2⟩ := hdesc _ hs
  simp only [readTriple] at h1 h2
  funext i
  fin_cases i <;> simp [proj013, step₁₂₃, onTriple, onPair, readPair, readTriple, h1, h2]

theorem proj013_step124 (hdesc : DescendsLeft R D π Y) {s : State X}
    (hs : D (readTriple s 0 3 4)) :
    proj013 π (step₁₂₄ R s) = onPair Y 0 2 (proj013 π s) := by
  obtain ⟨h1, h2⟩ := hdesc _ hs
  simp only [readTriple] at h1 h2
  funext i
  fin_cases i <;> simp [proj013, step₁₂₄, onTriple, onPair, readPair, readTriple, h1, h2]

theorem proj013_step134 (hdesc : DescendsLeft R D π Y) {s : State X}
    (hs : D (readTriple s 1 3 5)) :
    proj013 π (step₁₃₄ R s) = onPair Y 1 2 (proj013 π s) := by
  obtain ⟨h1, h2⟩ := hdesc _ hs
  simp only [readTriple] at h1 h2
  funext i
  fin_cases i <;> simp [proj013, step₁₃₄, onTriple, onPair, readPair, readTriple, h1, h2]

/-- Under `DescendsLeft`, the left tetrahedron path projects on slots `(0, 1, 3)` to the left
Yang–Baxter path of `Y`. -/
theorem leftPath_proj013 (hdesc : DescendsLeft R D π Y) {s : State X}
    (hs : PathsDomain R D s) :
    proj013 π (leftPath R s) = ybLeft Y (proj013 π s) := by
  have h0 : D (readTriple s 0 1 2) := (hs 0).1
  have h1 : D (readTriple (step₁₂₃ R s) 0 3 4) := (hs 1).1
  have h2 : D (readTriple (step₁₂₄ R (step₁₂₃ R s)) 1 3 5) := (hs 2).1
  simp only [leftPath, ybLeft]
  rw [proj013_step234 R π, proj013_step134 R D π Y hdesc h2,
    proj013_step124 R D π Y hdesc h1, proj013_step123 R D π Y hdesc h0]

/-- Under `DescendsLeft`, the right tetrahedron path projects on slots `(0, 1, 3)` to the right
Yang–Baxter path of `Y`. -/
theorem rightPath_proj013 (hdesc : DescendsLeft R D π Y) {s : State X}
    (hs : PathsDomain R D s) :
    proj013 π (rightPath R s) = ybRight Y (proj013 π s) := by
  have h1 : D (readTriple (step₂₃₄ R s) 1 3 5) := (hs 1).2
  have h2 : D (readTriple (step₁₃₄ R (step₂₃₄ R s)) 0 3 4) := (hs 2).2
  have h3 : D (readTriple (step₁₂₄ R (step₁₃₄ R (step₂₃₄ R s))) 0 1 2) := (hs 3).2
  simp only [rightPath, ybRight]
  rw [proj013_step123 R D π Y hdesc h3, proj013_step124 R D π Y hdesc h2,
    proj013_step134 R D π Y hdesc h1, proj013_step234 R π]

end Transport

/-! ### Partial gauge peeling and one-star recovery -/

section GaugePeeling

variable {A : X → Matrix (Fin 2) (Fin 2) K} {π : X → Z}

/-- Fixing `π` on slots `3, 4, 5` together with fibre left-rigidity at `sL 3, sL 4, sL 5` kills
the five gauge parameters `q 0, q 1, q 2, q 3, p 3` of an endpoint gauge element. -/
theorem gauge_peel_345 {sL sR : State X} {g : Gauge6 K}
    (hg : labels A sR = act6 g (labels A sL))
    (h3 : π (sR 3) = π (sL 3)) (h4 : π (sR 4) = π (sL 4)) (h5 : π (sR 5) = π (sL 5))
    (hr3 : FibreLeftRigidAt A π (sL 3)) (hr4 : FibreLeftRigidAt A π (sL 4))
    (hr5 : FibreLeftRigidAt A π (sL 5)) :
    g.2 0 = 1 ∧ g.2 1 = 1 ∧ g.2 2 = 1 ∧ g.2 3 = 1 ∧ g.1 3 = 1 := by
  obtain ⟨p, q⟩ := g
  have r5 : A (sR 5) = dg (((q 2)⁻¹ : Kˣ) : K) (((q 3)⁻¹ : Kˣ) : K) * A (sL 5) := congrFun hg 5
  obtain ⟨a2, a3⟩ := hr5 (sR 5) (q 2)⁻¹ (q 3)⁻¹ h5 r5
  have eq2 : q 2 = 1 := inv_eq_one.mp a2
  have eq3 : q 3 = 1 := inv_eq_one.mp a3
  have r4 : A (sR 4) = dg (((q 1)⁻¹ : Kˣ) : K) (((p 3)⁻¹ : Kˣ) : K) * A (sL 4) *
      dg 1 (q 3 : K) := congrFun hg 4
  rw [eq3, Units.val_one, dg_one_one, mul_one] at r4
  obtain ⟨a1, b3⟩ := hr4 (sR 4) (q 1)⁻¹ (p 3)⁻¹ h4 r4
  have eq1 : q 1 = 1 := inv_eq_one.mp a1
  have ep3 : p 3 = 1 := inv_eq_one.mp b3
  have r3 : A (sR 3) = dg (((q 0)⁻¹ : Kˣ) : K) 1 * A (sL 3) * dg 1 (p 3 : K) := congrFun hg 3
  rw [ep3, Units.val_one, dg_one_one, mul_one] at r3
  obtain ⟨a0, -⟩ := hr3 (sR 3) (q 0)⁻¹ 1 h3 (by rw [Units.val_one]; exact r3)
  have eq0 : q 0 = 1 := inv_eq_one.mp a0
  exact ⟨eq0, eq1, eq2, eq3, ep3⟩

/-- Fixing `π` on slots `0, 1, 3` together with fibre right-rigidity at `sL 0, sL 1, sL 3` kills
the five gauge parameters `p 0, p 1, p 2, p 3, q 0` of an endpoint gauge element. -/
theorem gauge_peel_013 {sL sR : State X} {g : Gauge6 K}
    (hg : labels A sR = act6 g (labels A sL))
    (h0 : π (sR 0) = π (sL 0)) (h1 : π (sR 1) = π (sL 1)) (h3 : π (sR 3) = π (sL 3))
    (hr0 : FibreRightRigidAt A π (sL 0)) (hr1 : FibreRightRigidAt A π (sL 1))
    (hr3 : FibreRightRigidAt A π (sL 3)) :
    g.1 0 = 1 ∧ g.1 1 = 1 ∧ g.1 2 = 1 ∧ g.1 3 = 1 ∧ g.2 0 = 1 := by
  obtain ⟨p, q⟩ := g
  have r0 : A (sR 0) = A (sL 0) * dg (p 0 : K) (p 1 : K) := congrFun hg 0
  obtain ⟨ep0, ep1⟩ := hr0 (sR 0) (p 0) (p 1) h0 r0
  have r1 : A (sR 1) = dg (((p 0)⁻¹ : Kˣ) : K) 1 * A (sL 1) * dg (q 0 : K) (p 2 : K) :=
    congrFun hg 1
  rw [ep0, inv_one, Units.val_one, dg_one_one, one_mul] at r1
  obtain ⟨eq0, ep2⟩ := hr1 (sR 1) (q 0) (p 2) h1 r1
  have r3 : A (sR 3) = dg (((q 0)⁻¹ : Kˣ) : K) 1 * A (sL 3) * dg 1 (p 3 : K) := congrFun hg 3
  rw [eq0, inv_one, Units.val_one, dg_one_one, one_mul] at r3
  obtain ⟨-, ep3⟩ := hr3 (sR 3) 1 (p 3) h3 (by rw [Units.val_one]; exact r3)
  exact ⟨ep0, ep1, ep2, ep3, eq0⟩

variable (A) (R : Triple X → Triple X) (D : Triple X → Prop)
  (hD : ∀ q, D q → ∀ q', LocalEquation A q q' ↔ q' = R q)
include hD

/-- **One-state theorem (right descent / slots 3, 4, 5):** if the `π`-projections of slots
`3, 4, 5` agree at the two endpoints and the family is fibre-left-rigid at `leftPath R s 3, 4, 5`,
then the two tetrahedron paths agree at `s`. -/
theorem paths_eq_of_proj345_eq_of_fibreLeftRigidAt (s : State X) (hs : PathsDomain R D s)
    (hΩ : Omega6 (labels A (leftPath R s))) (hdet : ∀ i, (A (rightPath R s i)).det ≠ 0)
    (hproj : proj345 π (leftPath R s) = proj345 π (rightPath R s))
    (hr3 : FibreLeftRigidAt A π (leftPath R s 3))
    (hr4 : FibreLeftRigidAt A π (leftPath R s 4))
    (hr5 : FibreLeftRigidAt A π (leftPath R s 5)) :
    leftPath R s = rightPath R s := by
  obtain ⟨⟨p, q⟩, hg⟩ := exists_endpoint_gauge A R D hD s hs hΩ hdet
  have hp3 : π (rightPath R s 3) = π (leftPath R s 3) := (congrFun hproj 0).symm
  have hp4 : π (rightPath R s 4) = π (leftPath R s 4) := (congrFun hproj 1).symm
  have hp5 : π (rightPath R s 5) = π (leftPath R s 5) := (congrFun hproj 2).symm
  obtain ⟨eq0, eq1, eq2, eq3, ep3⟩ := gauge_peel_345 hg hp3 hp4 hp5 hr3 hr4 hr5
  simp only at eq0 eq1 eq2 eq3 ep3
  -- Slots 3, 4, 5 have identical matrices, hence identical labels by local uniqueness on leftPath.
  have e3 : A (leftPath R s 3) = A (rightPath R s 3) := by
    have r3 : A (rightPath R s 3) =
        dg (((q 0)⁻¹ : Kˣ) : K) 1 * A (leftPath R s 3) * dg 1 (p 3 : K) := congrFun hg 3
    rw [eq0, ep3, inv_one, Units.val_one, dg_one_one, one_mul, mul_one] at r3
    exact r3.symm
  have e4 : A (leftPath R s 4) = A (rightPath R s 4) := by
    have r4 : A (rightPath R s 4) =
        dg (((q 1)⁻¹ : Kˣ) : K) (((p 3)⁻¹ : Kˣ) : K) * A (leftPath R s 4) * dg 1 (q 3 : K) :=
      congrFun hg 4
    rw [eq1, ep3, eq3, inv_one, Units.val_one, dg_one_one, one_mul, mul_one] at r4
    exact r4.symm
  have e5 : A (leftPath R s 5) = A (rightPath R s 5) := by
    have r5 : A (rightPath R s 5) =
        dg (((q 2)⁻¹ : Kˣ) : K) (((q 3)⁻¹ : Kˣ) : K) * A (leftPath R s 5) := congrFun hg 5
    rw [eq2, eq3, inv_one, Units.val_one, dg_one_one, one_mul] at r5
    exact r5.symm
  have p3 : leftPath R s 3 = (R (leftInputs R s 2)).2.1 := by
    simp [leftPath, leftInputs, step₂₃₄, step₁₃₄, onTriple]
  have p4 : leftPath R s 4 = (R (leftInputs R s 3)).2.1 := by
    simp [leftPath, leftInputs, step₂₃₄, onTriple]
  have p5 : leftPath R s 5 = (R (leftInputs R s 3)).2.2 := by
    simp [leftPath, leftInputs, step₂₃₄, onTriple]
  have s3 : leftPath R s 3 = rightPath R s 3 := by
    rw [p3]
    exact (output_eq_of_matrix_eq A R D hD (hs 2).1).2.1 (by rw [← p3]; exact e3)
  have s4 : leftPath R s 4 = rightPath R s 4 := by
    rw [p4]
    exact (output_eq_of_matrix_eq A R D hD (hs 3).1).2.1 (by rw [← p4]; exact e4)
  have s5 : leftPath R s 5 = rightPath R s 5 := by
    rw [p5]
    exact (output_eq_of_matrix_eq A R D hD (hs 3).1).2.2 (by rw [← p5]; exact e5)
  -- Slots 0, 1, 2 differ by a local `Torus3` gauge `(p 0, p 1, p 2)`, so their three-factor
  -- product agrees; local uniqueness at the last input of the right path recovers slots 0, 1, 2.
  have h012 : (A (rightPath R s 0), A (rightPath R s 1), A (rightPath R s 2)) =
      gauge3 (p 0, p 1, p 2) (A (leftPath R s 0), A (leftPath R s 1), A (leftPath R s 2)) := by
    have r0 : A (rightPath R s 0) = A (leftPath R s 0) * dg (p 0 : K) (p 1 : K) := congrFun hg 0
    have r1 : A (rightPath R s 1) =
        dg (((p 0)⁻¹ : Kˣ) : K) 1 * A (leftPath R s 1) * dg (q 0 : K) (p 2 : K) := congrFun hg 1
    have r2 : A (rightPath R s 2) =
        dg (((p 1)⁻¹ : Kˣ) : K) (((p 2)⁻¹ : Kˣ) : K) * A (leftPath R s 2) *
          dg (q 1 : K) (q 2 : K) := congrFun hg 2
    rw [eq0, Units.val_one] at r1
    rw [eq1, eq2, Units.val_one, dg_one_one, mul_one] at r2
    simp only [gauge3, Prod.mk.injEq]
    exact ⟨r0, r1, r2⟩
  have hprod : prod3 (A (leftPath R s 0), A (leftPath R s 1), A (leftPath R s 2)) =
      prod3 (A (rightPath R s 0), A (rightPath R s 1), A (rightPath R s 2)) := by
    rw [h012, prod3_gauge3]
  have hr_out : (rightPath R s 0, rightPath R s 1, rightPath R s 2) =
      R (rightInputs R s 3) := by
    simp [rightPath, rightInputs, step₁₂₃, onTriple]
  have hlocR : LocalEquation A (rightInputs R s 3)
      (rightPath R s 0, rightPath R s 1, rightPath R s 2) := by
    rw [hr_out]
    exact (hD _ (hs 3).2 _).mpr rfl
  have hlocL : LocalEquation A (rightInputs R s 3)
      (leftPath R s 0, leftPath R s 1, leftPath R s 2) := by
    show prod3 (A (leftPath R s 0), A (leftPath R s 1), A (leftPath R s 2)) = _
    rw [hprod]
    exact hlocR
  have h012_eq : (leftPath R s 0, leftPath R s 1, leftPath R s 2) =
      (rightPath R s 0, rightPath R s 1, rightPath R s 2) := by
    rw [hr_out]
    exact (hD _ (hs 3).2 _).mp hlocL
  simp only [Prod.mk.injEq] at h012_eq
  obtain ⟨s0, s1, s2⟩ := h012_eq
  funext i
  fin_cases i
  exacts [s0, s1, s2, s3, s4, s5]

/-- **One-state theorem (left descent / slots 0, 1, 3):** mirror of
`paths_eq_of_proj345_eq_of_fibreLeftRigidAt` using fibre right-rigidity on slots `0, 1, 3` and
one-star recovery on slots `(2, 4, 5)` via the last input of the left path. -/
theorem paths_eq_of_proj013_eq_of_fibreRightRigidAt (s : State X) (hs : PathsDomain R D s)
    (hΩ : Omega6 (labels A (leftPath R s))) (hdet : ∀ i, (A (rightPath R s i)).det ≠ 0)
    (hproj : proj013 π (leftPath R s) = proj013 π (rightPath R s))
    (hr0 : FibreRightRigidAt A π (leftPath R s 0))
    (hr1 : FibreRightRigidAt A π (leftPath R s 1))
    (hr3 : FibreRightRigidAt A π (leftPath R s 3)) :
    leftPath R s = rightPath R s := by
  obtain ⟨⟨p, q⟩, hg⟩ := exists_endpoint_gauge A R D hD s hs hΩ hdet
  have hp0 : π (rightPath R s 0) = π (leftPath R s 0) := (congrFun hproj 0).symm
  have hp1 : π (rightPath R s 1) = π (leftPath R s 1) := (congrFun hproj 1).symm
  have hp3 : π (rightPath R s 3) = π (leftPath R s 3) := (congrFun hproj 2).symm
  obtain ⟨ep0, ep1, ep2, ep3, eq0⟩ := gauge_peel_013 hg hp0 hp1 hp3 hr0 hr1 hr3
  simp only at ep0 ep1 ep2 ep3 eq0
  have e0 : A (leftPath R s 0) = A (rightPath R s 0) := by
    have r0 : A (rightPath R s 0) = A (leftPath R s 0) * dg (p 0 : K) (p 1 : K) := congrFun hg 0
    rw [ep0, ep1, Units.val_one, dg_one_one, mul_one] at r0
    exact r0.symm
  have e1 : A (leftPath R s 1) = A (rightPath R s 1) := by
    have r1 : A (rightPath R s 1) =
        dg (((p 0)⁻¹ : Kˣ) : K) 1 * A (leftPath R s 1) * dg (q 0 : K) (p 2 : K) := congrFun hg 1
    rw [ep0, ep2, eq0, inv_one, Units.val_one, dg_one_one, one_mul, mul_one] at r1
    exact r1.symm
  have e3 : A (leftPath R s 3) = A (rightPath R s 3) := by
    have r3 : A (rightPath R s 3) =
        dg (((q 0)⁻¹ : Kˣ) : K) 1 * A (leftPath R s 3) * dg 1 (p 3 : K) := congrFun hg 3
    rw [ep3, eq0, inv_one, Units.val_one, dg_one_one, one_mul, mul_one] at r3
    exact r3.symm
  have p0 : leftPath R s 0 = (R (leftInputs R s 1)).1 := by
    simp [leftPath, leftInputs, step₂₃₄, step₁₃₄, step₁₂₄, onTriple]
  have p1 : leftPath R s 1 = (R (leftInputs R s 2)).1 := by
    simp [leftPath, leftInputs, step₂₃₄, step₁₃₄, onTriple]
  have p3 : leftPath R s 3 = (R (leftInputs R s 2)).2.1 := by
    simp [leftPath, leftInputs, step₂₃₄, step₁₃₄, onTriple]
  have s0 : leftPath R s 0 = rightPath R s 0 := by
    rw [p0]
    exact (output_eq_of_matrix_eq A R D hD (hs 1).1).1 (by rw [← p0]; exact e0)
  have s1 : leftPath R s 1 = rightPath R s 1 := by
    rw [p1]
    exact (output_eq_of_matrix_eq A R D hD (hs 2).1).1 (by rw [← p1]; exact e1)
  have s3 : leftPath R s 3 = rightPath R s 3 := by
    rw [p3]
    exact (output_eq_of_matrix_eq A R D hD (hs 2).1).2.1 (by rw [← p3]; exact e3)
  have h245 : (A (rightPath R s 2), A (rightPath R s 4), A (rightPath R s 5)) =
      gauge3 (q 1, q 2, q 3) (A (leftPath R s 2), A (leftPath R s 4), A (leftPath R s 5)) := by
    have r2 : A (rightPath R s 2) =
        dg (((p 1)⁻¹ : Kˣ) : K) (((p 2)⁻¹ : Kˣ) : K) * A (leftPath R s 2) *
          dg (q 1 : K) (q 2 : K) := congrFun hg 2
    have r4 : A (rightPath R s 4) =
        dg (((q 1)⁻¹ : Kˣ) : K) (((p 3)⁻¹ : Kˣ) : K) * A (leftPath R s 4) * dg 1 (q 3 : K) :=
      congrFun hg 4
    have r5 : A (rightPath R s 5) =
        dg (((q 2)⁻¹ : Kˣ) : K) (((q 3)⁻¹ : Kˣ) : K) * A (leftPath R s 5) := congrFun hg 5
    rw [ep1, ep2, inv_one, Units.val_one, dg_one_one, one_mul] at r2
    rw [ep3, inv_one, Units.val_one] at r4
    simp only [gauge3, Prod.mk.injEq]
    exact ⟨r2, r4, r5⟩
  have hprod : prod3 (A (rightPath R s 2), A (rightPath R s 4), A (rightPath R s 5)) =
      prod3 (A (leftPath R s 2), A (leftPath R s 4), A (leftPath R s 5)) := by
    rw [h245, prod3_gauge3]
  have hl_out : (leftPath R s 2, leftPath R s 4, leftPath R s 5) =
      R (leftInputs R s 3) := by
    simp [leftPath, leftInputs, step₂₃₄, onTriple]
  have hlocL : LocalEquation A (leftInputs R s 3)
      (leftPath R s 2, leftPath R s 4, leftPath R s 5) := by
    rw [hl_out]
    exact (hD _ (hs 3).1 _).mpr rfl
  have hlocR : LocalEquation A (leftInputs R s 3)
      (rightPath R s 2, rightPath R s 4, rightPath R s 5) := by
    show prod3 (A (rightPath R s 2), A (rightPath R s 4), A (rightPath R s 5)) = _
    rw [hprod]
    exact hlocL
  have h245_eq : (rightPath R s 2, rightPath R s 4, rightPath R s 5) =
      (leftPath R s 2, leftPath R s 4, leftPath R s 5) := by
    rw [hl_out]
    exact (hD _ (hs 3).1 _).mp hlocR
  simp only [Prod.mk.injEq] at h245_eq
  obtain ⟨s2, s4, s5⟩ := h245_eq
  funext i
  fin_cases i
  exacts [s0, s1, s2.symm, s3, s4.symm, s5.symm]

/-! ### Main pointwise Yang–Baxter subquotient criteria -/

/-- **Pointwise Yang–Baxter subquotient criterion (slots 2, 3 → Y, fibre left-rigid).** -/
theorem paths_eq_of_ybSubquotient_right (Y : Z × Z → Z × Z)
    (hdesc : DescendsRight R D π Y) (s : State X) (hs : PathsDomain R D s)
    (hΩ : Omega6 (labels A (leftPath R s))) (hdet : ∀ i, (A (rightPath R s i)).det ≠ 0)
    (hyb : ybLeft Y (proj345 π s) = ybRight Y (proj345 π s))
    (hr3 : FibreLeftRigidAt A π (leftPath R s 3))
    (hr4 : FibreLeftRigidAt A π (leftPath R s 4))
    (hr5 : FibreLeftRigidAt A π (leftPath R s 5)) :
    leftPath R s = rightPath R s := by
  have hproj : proj345 π (leftPath R s) = proj345 π (rightPath R s) := by
    rw [leftPath_proj345 R D π Y hdesc hs, rightPath_proj345 R D π Y hdesc hs, hyb]
  exact paths_eq_of_proj345_eq_of_fibreLeftRigidAt A R D hD s hs hΩ hdet hproj hr3 hr4 hr5

/-- **Pointwise Yang–Baxter subquotient criterion (slots 1, 2 → Y, fibre right-rigid).** -/
theorem paths_eq_of_ybSubquotient_left (Y : Z × Z → Z × Z)
    (hdesc : DescendsLeft R D π Y) (s : State X) (hs : PathsDomain R D s)
    (hΩ : Omega6 (labels A (leftPath R s))) (hdet : ∀ i, (A (rightPath R s i)).det ≠ 0)
    (hyb : ybLeft Y (proj013 π s) = ybRight Y (proj013 π s))
    (hr0 : FibreRightRigidAt A π (leftPath R s 0))
    (hr1 : FibreRightRigidAt A π (leftPath R s 1))
    (hr3 : FibreRightRigidAt A π (leftPath R s 3)) :
    leftPath R s = rightPath R s := by
  have hproj : proj013 π (leftPath R s) = proj013 π (rightPath R s) := by
    rw [leftPath_proj013 R D π Y hdesc hs, rightPath_proj013 R D π Y hdesc hs, hyb]
  exact paths_eq_of_proj013_eq_of_fibreRightRigidAt A R D hD s hs hΩ hdet hproj hr0 hr1 hr3

/-- Corollary when `Y` is a global Yang–Baxter map (`NSimplex.IsYangBaxterMap Y`), right side. -/
theorem paths_eq_of_isYangBaxterMap_right (Y : Z × Z → Z × Z)
    (hdesc : DescendsRight R D π Y) (hyb : IsYangBaxterMap Y) (s : State X)
    (hs : PathsDomain R D s) (hΩ : Omega6 (labels A (leftPath R s)))
    (hdet : ∀ i, (A (rightPath R s i)).det ≠ 0)
    (hr3 : FibreLeftRigidAt A π (leftPath R s 3))
    (hr4 : FibreLeftRigidAt A π (leftPath R s 4))
    (hr5 : FibreLeftRigidAt A π (leftPath R s 5)) :
    leftPath R s = rightPath R s :=
  paths_eq_of_ybSubquotient_right A R D hD Y hdesc s hs hΩ hdet (hyb _) hr3 hr4 hr5

/-- Corollary when `Y` is a global Yang–Baxter map (`NSimplex.IsYangBaxterMap Y`), left side. -/
theorem paths_eq_of_isYangBaxterMap_left (Y : Z × Z → Z × Z)
    (hdesc : DescendsLeft R D π Y) (hyb : IsYangBaxterMap Y) (s : State X)
    (hs : PathsDomain R D s) (hΩ : Omega6 (labels A (leftPath R s)))
    (hdet : ∀ i, (A (rightPath R s i)).det ≠ 0)
    (hr0 : FibreRightRigidAt A π (leftPath R s 0))
    (hr1 : FibreRightRigidAt A π (leftPath R s 1))
    (hr3 : FibreRightRigidAt A π (leftPath R s 3)) :
    leftPath R s = rightPath R s :=
  paths_eq_of_ybSubquotient_left A R D hD Y hdesc s hs hΩ hdet (hyb _) hr0 hr1 hr3

end GaugePeeling

/-! ### Generic and polynomial forms -/

section Generic

variable {n : ℕ} (A : (Fin n → K) → Matrix (Fin 2) (Fin 2) K)
  {R : Triple (Fin n → K) → Triple (Fin n → K)}
  (π : (Fin n → K) → Z) (Y : Z × Z → Z × Z)
  (hR : DominantSteps R)
  (hloc : Generically fun y : Fin 3 × Fin n → K ↦
    ∀ q', LocalEquation A (tripleOf y) q' ↔ q' = R (tripleOf y))
  (hdet : Generically fun p ↦ (A p).det ≠ 0)
include hR hloc hdet

/-- **Generic Yang–Baxter subquotient criterion, right descent, with `Omega6` explicit.** -/
theorem generically_tetrahedron_of_ybSubquotient_right_omega
    (hΩ : Generically fun x ↦ Omega6 (labels A (leftPath R (stateOf x))))
    (hdesc : Generically fun y : Fin 3 × Fin n → K ↦
      π (R (tripleOf y)).2.1 = (Y (π (tripleOf y).2.1, π (tripleOf y).2.2)).1 ∧
        π (R (tripleOf y)).2.2 = (Y (π (tripleOf y).2.1, π (tripleOf y).2.2)).2)
    (hyb : Generically fun x : Fin 6 × Fin n → K ↦
      ybLeft Y (proj345 π (stateOf x)) = ybRight Y (proj345 π (stateOf x)))
    (hrig : Generically fun p ↦ FibreLeftRigidAt A π p) :
    Generically fun x : Fin 6 × Fin n → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) := by
  let D : Triple (Fin n → K) → Prop := fun q ↦
    (∀ q', LocalEquation A q q' ↔ q' = R q) ∧
      (π (R q).2.1 = (Y (π q.2.1, π q.2.2)).1 ∧ π (R q).2.2 = (Y (π q.2.1, π q.2.2)).2)
  have hD_gen : Generically fun y : Fin 3 × Fin n → K ↦ D (tripleOf y) := hloc.and hdesc
  have hpd := generically_pathsDomain hR hD_gen
  refine ((hpd.and (generically_rightPath hR hdet)).and
    ((hΩ.and hyb).and (generically_leftPath hR hrig))).mono fun x hx ↦ ?_
  obtain ⟨⟨hs, hrdet⟩, ⟨hΩx, hybx⟩, hrigx⟩ := hx
  exact paths_eq_of_ybSubquotient_right A R D (fun _ hq ↦ hq.1) Y (fun _ hq ↦ hq.2) (stateOf x)
    hs hΩx hrdet hybx (hrigx 3) (hrigx 4) (hrigx 5)

/-- **Generic Yang–Baxter subquotient criterion, right descent.** -/
theorem generically_tetrahedron_of_ybSubquotient_right
    (hdiag : Generically fun p ↦ A p 0 0 ≠ 0 ∧ A p 1 1 ≠ 0)
    (hdesc : Generically fun y : Fin 3 × Fin n → K ↦
      π (R (tripleOf y)).2.1 = (Y (π (tripleOf y).2.1, π (tripleOf y).2.2)).1 ∧
        π (R (tripleOf y)).2.2 = (Y (π (tripleOf y).2.1, π (tripleOf y).2.2)).2)
    (hyb : Generically fun x : Fin 6 × Fin n → K ↦
      ybLeft Y (proj345 π (stateOf x)) = ybRight Y (proj345 π (stateOf x)))
    (hrig : Generically fun p ↦ FibreLeftRigidAt A π p) :
    Generically fun x : Fin 6 × Fin n → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) :=
  generically_tetrahedron_of_ybSubquotient_right_omega A π Y hR hloc hdet
    (generically_omega6_leftPath A hR hdet hdiag) hdesc hyb hrig

/-- **Generic Yang–Baxter subquotient criterion, left descent, with `Omega6` explicit.** -/
theorem generically_tetrahedron_of_ybSubquotient_left_omega
    (hΩ : Generically fun x ↦ Omega6 (labels A (leftPath R (stateOf x))))
    (hdesc : Generically fun y : Fin 3 × Fin n → K ↦
      π (R (tripleOf y)).1 = (Y (π (tripleOf y).1, π (tripleOf y).2.1)).1 ∧
        π (R (tripleOf y)).2.1 = (Y (π (tripleOf y).1, π (tripleOf y).2.1)).2)
    (hyb : Generically fun x : Fin 6 × Fin n → K ↦
      ybLeft Y (proj013 π (stateOf x)) = ybRight Y (proj013 π (stateOf x)))
    (hrig : Generically fun p ↦ FibreRightRigidAt A π p) :
    Generically fun x : Fin 6 × Fin n → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) := by
  let D : Triple (Fin n → K) → Prop := fun q ↦
    (∀ q', LocalEquation A q q' ↔ q' = R q) ∧
      (π (R q).1 = (Y (π q.1, π q.2.1)).1 ∧ π (R q).2.1 = (Y (π q.1, π q.2.1)).2)
  have hD_gen : Generically fun y : Fin 3 × Fin n → K ↦ D (tripleOf y) := hloc.and hdesc
  have hpd := generically_pathsDomain hR hD_gen
  refine ((hpd.and (generically_rightPath hR hdet)).and
    ((hΩ.and hyb).and (generically_leftPath hR hrig))).mono fun x hx ↦ ?_
  obtain ⟨⟨hs, hrdet⟩, ⟨hΩx, hybx⟩, hrigx⟩ := hx
  exact paths_eq_of_ybSubquotient_left A R D (fun _ hq ↦ hq.1) Y (fun _ hq ↦ hq.2) (stateOf x)
    hs hΩx hrdet hybx (hrigx 0) (hrigx 1) (hrigx 3)

/-- **Generic Yang–Baxter subquotient criterion, left descent.** -/
theorem generically_tetrahedron_of_ybSubquotient_left
    (hdiag : Generically fun p ↦ A p 0 0 ≠ 0 ∧ A p 1 1 ≠ 0)
    (hdesc : Generically fun y : Fin 3 × Fin n → K ↦
      π (R (tripleOf y)).1 = (Y (π (tripleOf y).1, π (tripleOf y).2.1)).1 ∧
        π (R (tripleOf y)).2.1 = (Y (π (tripleOf y).1, π (tripleOf y).2.1)).2)
    (hyb : Generically fun x : Fin 6 × Fin n → K ↦
      ybLeft Y (proj013 π (stateOf x)) = ybRight Y (proj013 π (stateOf x)))
    (hrig : Generically fun p ↦ FibreRightRigidAt A π p) :
    Generically fun x : Fin 6 × Fin n → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) :=
  generically_tetrahedron_of_ybSubquotient_left_omega A π Y hR hloc hdet
    (generically_omega6_leftPath A hR hdet hdiag) hdesc hyb hrig

end Generic

section CoordinatePullback

variable {n : ℕ}

/-- Pull back a generic Yang–Baxter identity on `Fin 3 → K` to slots `(3, 4, 5)` along a single
coordinate projection `p ↦ p k`. -/
theorem generically_yb_proj345_coord (k : Fin n) {Y : K × K → K × K}
    (hyb : Generically fun z : Fin 3 → K ↦ ybLeft Y z = ybRight Y z) :
    Generically fun x : Fin 6 × Fin n → K ↦
      ybLeft Y (proj345 (fun p : Fin n → K ↦ p k) (stateOf x)) =
        ybRight Y (proj345 (fun p : Fin n → K ↦ p k) (stateOf x)) := by
  let f : Fin 3 → Fin 6 × Fin n := fun i ↦ (![3, 4, 5] i, k)
  have hf : Function.Injective f := by
    intro a b h
    have h1 := (Prod.mk.inj h).1
    fin_cases a <;> fin_cases b <;> simp_all
  refine (generically_comp_injective f hf hyb).mono fun x hx ↦ ?_
  have heq : x ∘ f = proj345 (fun p : Fin n → K ↦ p k) (stateOf x) := by
    funext i
    fin_cases i <;> rfl
  rwa [heq] at hx

/-- Pull back a generic Yang–Baxter identity on `Fin 3 → K` to slots `(0, 1, 3)` along a single
coordinate projection `p ↦ p k`. -/
theorem generically_yb_proj013_coord (k : Fin n) {Y : K × K → K × K}
    (hyb : Generically fun z : Fin 3 → K ↦ ybLeft Y z = ybRight Y z) :
    Generically fun x : Fin 6 × Fin n → K ↦
      ybLeft Y (proj013 (fun p : Fin n → K ↦ p k) (stateOf x)) =
        ybRight Y (proj013 (fun p : Fin n → K ↦ p k) (stateOf x)) := by
  let f : Fin 3 → Fin 6 × Fin n := fun i ↦ (![0, 1, 3] i, k)
  have hf : Function.Injective f := by
    intro a b h
    have h1 := (Prod.mk.inj h).1
    fin_cases a <;> fin_cases b <;> simp_all
  refine (generically_comp_injective f hf hyb).mono fun x hx ↦ ?_
  have heq : x ∘ f = proj013 (fun p : Fin n → K ↦ p k) (stateOf x) := by
    funext i
    fin_cases i <;> rfl
  rwa [heq] at hx

end CoordinatePullback

/-! ### Polynomial families -/

section Poly

variable {n : ℕ}
  (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) K))
  {R : Triple (Fin n → K) → Triple (Fin n → K)}
  (π : (Fin n → K) → Z) (Y : Z × Z → Z × Z)
  (hR : DominantSteps R)
  (hloc : Generically fun y : Fin 3 × Fin n → K ↦
    ∀ q', LocalEquation (evalBlock A) (tripleOf y) q' ↔ q' = R (tripleOf y))
  (hA : A.det ≠ 0) (ha : A 0 0 ≠ 0) (hd : A 1 1 ≠ 0)
include hR hloc hA ha hd

/-- **Generic Yang–Baxter subquotient criterion for polynomial families, right descent.** -/
theorem generically_tetrahedron_of_ybSubquotient_right_poly
    (hdesc : Generically fun y : Fin 3 × Fin n → K ↦
      π (R (tripleOf y)).2.1 = (Y (π (tripleOf y).2.1, π (tripleOf y).2.2)).1 ∧
        π (R (tripleOf y)).2.2 = (Y (π (tripleOf y).2.1, π (tripleOf y).2.2)).2)
    (hyb : Generically fun x : Fin 6 × Fin n → K ↦
      ybLeft Y (proj345 π (stateOf x)) = ybRight Y (proj345 π (stateOf x)))
    (hrig : Generically fun p ↦ FibreLeftRigidAt (evalBlock A) π p) :
    Generically fun x : Fin 6 × Fin n → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) :=
  generically_tetrahedron_of_ybSubquotient_right (evalBlock A) π Y hR hloc
    (generically_det_ne_zero hA) (generically_diag_ne_zero ha hd) hdesc hyb hrig

/-- **Generic Yang–Baxter subquotient criterion for polynomial families, left descent.** -/
theorem generically_tetrahedron_of_ybSubquotient_left_poly
    (hdesc : Generically fun y : Fin 3 × Fin n → K ↦
      π (R (tripleOf y)).1 = (Y (π (tripleOf y).1, π (tripleOf y).2.1)).1 ∧
        π (R (tripleOf y)).2.1 = (Y (π (tripleOf y).1, π (tripleOf y).2.1)).2)
    (hyb : Generically fun x : Fin 6 × Fin n → K ↦
      ybLeft Y (proj013 π (stateOf x)) = ybRight Y (proj013 π (stateOf x)))
    (hrig : Generically fun p ↦ FibreRightRigidAt (evalBlock A) π p) :
    Generically fun x : Fin 6 × Fin n → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) :=
  generically_tetrahedron_of_ybSubquotient_left (evalBlock A) π Y hR hloc
    (generically_det_ne_zero hA) (generically_diag_ne_zero ha hd) hdesc hyb hrig

end Poly

end IntegrableSystems.Simplex.YBSubquotient
