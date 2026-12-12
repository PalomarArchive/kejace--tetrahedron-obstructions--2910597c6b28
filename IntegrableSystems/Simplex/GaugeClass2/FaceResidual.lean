module

public import IntegrableSystems.Simplex.GaugeClass2.Rigid
public import IntegrableSystems.Simplex.TGL2Birational.Family
public import IntegrableSystems.Simplex.TGL2BirSurface.Family
public import IntegrableSystems.Simplex.TGL2BirSurface2.Family

/-!
# Face-supported residual gauge: a necessary condition for the tetrahedron equation

S-CLASS-DIM asks whether a tetrahedron map forces injectivity of the six-factor product modulo
residual gauge that preserves the family and commutes with `R`. On `Omega6`, non-injectivity at a
state `t` means a nontrivial `g : Gauge6 K` with `g · A(t) ∈ A(X)⁶` (a *residual element at `t`*).

This file proves the conjecture's prediction for residual elements supported on one face of a
final local step. Two subtori of `Gauge6` act on a single face only:

* `faceG012 u` (`q = 1`, `p₃ = 1`, `p = (u₀, u₁, u₂)`) acts on slots `0, 1, 2` by the three-factor
  torus `gauge3 u` and fixes slots `3, 4, 5`; the face `012` is written by the last step of the
  right path;
* `faceG245 u` (`p = 1`, `q₀ = 1`, `(q₁, q₂, q₃) = u`) acts on slots `2, 4, 5` by `gauge3 u` and fixes
  slots `0, 1, 3`; the face `245` is written by the last step of the left path.

Results (original local iff, invertible blocks, any carrier):

* `faceG012_residual_right`, `faceG245_residual_left`: at the right (resp. left) endpoint every
  face-`012` (resp. face-`245`) residual element is trivial. This is local uniqueness: such an
  element would give a second output of the same local input.
* `paths_ne_of_faceG012_residual`, `paths_ne_of_faceG245_residual`: a nontrivial face-`012`
  residual element at the left endpoint, or a nontrivial face-`245` residual element at the right
  endpoint, makes the two paths differ at that state. Such an element does not commute with `R`
  (it moves an actual output of `R` to a different solution of the same local equation).
* `faceResidual_trivial_of_tetrahedron`: for a tetrahedron map every endpoint admits no
  nontrivial residual element of either face torus.

Test cases (`GlobalStab`, the subgroup of `Gauge6` that maps every label tuple of the family into
the family): for the hyperplane family of `TGL2Birational`, the Borel surface of `TGL2BirSurface`
and the surface of `TGL2BirSurface2`, the global stabilizer is trivial
(`globalStab_birational`, `globalStab_birSurface` when `2 ≠ 0`, `globalStab_birSurface2`), so the
residual clause of S-CLASS-DIM is empty for them. These families fail the tetrahedron equation,
so they are consistent with S-CLASS-DIM but do not test its "only if" direction. Their residual
elements at generic endpoints are not face-supported (informal computation, not kernel-checked:
for the hyperplane family a face-`012` residual at a generic tuple forces `p₀ = p₁ = p₂ = λ` and
then `λ = 1`), so the face criterion does not detect their failure.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass2

open Matrix GroupTetrahedronMaps RefactorizationPrinciple TrackT.LaxEmbeddingBridge
open TrackT.InvertibleLaxEmbedding TrackT.LaxOutputSeparation GaugeClass

variable {K X : Type*} [Field K]

/-! ### The two face tori -/

/-- The face-`012` torus: `p = (u₀, u₁, u₂, 1)`, `q = 1`. -/
def faceG012 (u : Fin 3 → Kˣ) : Gauge6 K := (![u 0, u 1, u 2, 1], 1)

/-- The face-`245` torus: `p = 1`, `q = (1, u₀, u₁, u₂)`. -/
def faceG245 (u : Fin 3 → Kˣ) : Gauge6 K := (1, ![1, u 0, u 1, u 2])

theorem faceG012_face (u : Fin 3 → Kˣ) (s : Blocks K) :
    (act6 (faceG012 u) s 0, act6 (faceG012 u) s 1, act6 (faceG012 u) s 2) =
      gauge3 (u 0, u 1, u 2) (s 0, s 1, s 2) := by
  simp [act6, gauge3, faceG012, dg_one_one]

theorem faceG012_fix (u : Fin 3 → Kˣ) (s : Blocks K) (i : Fin 6) (hi : Star.last.Mem i) :
    act6 (faceG012 u) s i = s i := by
  rcases hi with rfl | rfl | rfl <;> simp [act6, faceG012, dg_one_one]

theorem faceG245_face (u : Fin 3 → Kˣ) (s : Blocks K) :
    (act6 (faceG245 u) s 2, act6 (faceG245 u) s 4, act6 (faceG245 u) s 5) =
      gauge3 (u 0, u 1, u 2) (s 2, s 4, s 5) := by
  simp [act6, gauge3, faceG245, dg_one_one]

theorem faceG245_fix (u : Fin 3 → Kˣ) (s : Blocks K) (i : Fin 6) (hi : Star.first.Mem i) :
    act6 (faceG245 u) s i = s i := by
  rcases hi with rfl | rfl | rfl <;> simp [act6, faceG245, dg_one_one]

/-! ### Local uniqueness excludes face residuals at the final step -/

section Face

variable (A : X → Matrix (Fin 2) (Fin 2) K) (R : Triple X → Triple X)
  (hdet : ∀ x, (A x).det ≠ 0) (h : ∀ q q', LocalEquation A q q' ↔ q' = R q)

include hdet h

/-- At the right endpoint, every face-`012` residual element is trivial. -/
theorem faceG012_residual_right (s : State X) (u : Fin 3 → Kˣ) (t' : State X)
    (ht' : labels A t' = act6 (faceG012 u) (labels A (rightPath R s))) : faceG012 u = 1 := by
  let q := readTriple (step₁₂₄ R (step₁₃₄ R (step₂₃₄ R s))) 0 1 2
  have hq : readTriple (rightPath R s) 0 1 2 = R q := by
    simp [q, rightPath, step₁₂₃, onTriple, readTriple]
  have hR : LocalEquation A q (readTriple (rightPath R s) 0 1 2) := by
    rw [hq]; exact (h q (R q)).mpr rfl
  have hf := faceG012_face u (labels A (rightPath R s))
  have hl : LocalEquation A q (readTriple t' 0 1 2) := by
    have e := prod3_gauge3 (u 0, u 1, u 2) (labels A (rightPath R s) 0,
      labels A (rightPath R s) 1, labels A (rightPath R s) 2)
    rw [← hf, ← ht'] at e
    simpa only [LocalEquation, readTriple, prod3, labels] using e.trans hR
  have ht := ((h q _).mp hl).trans hq.symm
  have hlab : labels A t' = labels A (rightPath R s) := by
    funext i
    fin_cases i
    · exact congrArg (fun x ↦ A x) (congrArg Prod.fst ht)
    · exact congrArg (fun x ↦ A x) (congrArg (fun q : Triple X ↦ q.2.1) ht)
    · exact congrArg (fun x ↦ A x) (congrArg (fun q : Triple X ↦ q.2.2) ht)
    · exact (congrFun ht' 3).trans (faceG012_fix u _ 3 (Or.inl rfl))
    · exact (congrFun ht' 4).trans (faceG012_fix u _ 4 (Or.inr (Or.inl rfl)))
    · exact (congrFun ht' 5).trans (faceG012_fix u _ 5 (Or.inr (Or.inr rfl)))
  exact act6_injective (fun _ ↦ hdet _) ((ht'.symm.trans hlab).trans (act6_one _).symm)

/-- At the left endpoint, every face-`245` residual element is trivial. -/
theorem faceG245_residual_left (s : State X) (u : Fin 3 → Kˣ) (t' : State X)
    (ht' : labels A t' = act6 (faceG245 u) (labels A (leftPath R s))) : faceG245 u = 1 := by
  let q := readTriple (step₁₃₄ R (step₁₂₄ R (step₁₂₃ R s))) 2 4 5
  have hq : readTriple (leftPath R s) 2 4 5 = R q := by
    simp [q, leftPath, step₂₃₄, onTriple, readTriple]
  have hR : LocalEquation A q (readTriple (leftPath R s) 2 4 5) := by
    rw [hq]; exact (h q (R q)).mpr rfl
  have hf := faceG245_face u (labels A (leftPath R s))
  have hl : LocalEquation A q (readTriple t' 2 4 5) := by
    have e := prod3_gauge3 (u 0, u 1, u 2) (labels A (leftPath R s) 2,
      labels A (leftPath R s) 4, labels A (leftPath R s) 5)
    rw [← hf, ← ht'] at e
    simpa only [LocalEquation, readTriple, prod3, labels] using e.trans hR
  have ht := ((h q _).mp hl).trans hq.symm
  have hlab : labels A t' = labels A (leftPath R s) := by
    funext i
    fin_cases i
    · exact (congrFun ht' 0).trans (faceG245_fix u _ 0 (Or.inl rfl))
    · exact (congrFun ht' 1).trans (faceG245_fix u _ 1 (Or.inr (Or.inl rfl)))
    · exact congrArg (fun x ↦ A x) (congrArg Prod.fst ht)
    · exact (congrFun ht' 3).trans (faceG245_fix u _ 3 (Or.inr (Or.inr rfl)))
    · exact congrArg (fun x ↦ A x) (congrArg (fun q : Triple X ↦ q.2.1) ht)
    · exact congrArg (fun x ↦ A x) (congrArg (fun q : Triple X ↦ q.2.2) ht)
  exact act6_injective (fun _ ↦ hdet _) ((ht'.symm.trans hlab).trans (act6_one _).symm)

/-- **Necessary condition.** A nontrivial face-`012` residual element at the left endpoint makes
the two paths differ. -/
theorem paths_ne_of_faceG012_residual (s : State X) (u : Fin 3 → Kˣ) (hu : faceG012 u ≠ 1)
    (t' : State X) (ht' : labels A t' = act6 (faceG012 u) (labels A (leftPath R s))) :
    leftPath R s ≠ rightPath R s := by
  intro he
  rw [he] at ht'
  exact hu (faceG012_residual_right A R hdet h s u t' ht')

/-- **Necessary condition.** A nontrivial face-`245` residual element at the right endpoint makes
the two paths differ. -/
theorem paths_ne_of_faceG245_residual (s : State X) (u : Fin 3 → Kˣ) (hu : faceG245 u ≠ 1)
    (t' : State X) (ht' : labels A t' = act6 (faceG245 u) (labels A (rightPath R s))) :
    leftPath R s ≠ rightPath R s := by
  intro he
  rw [← he] at ht'
  exact hu (faceG245_residual_left A R hdet h s u t' ht')

/-- For a tetrahedron map, no endpoint admits a nontrivial residual element of either face
torus. -/
theorem faceResidual_trivial_of_tetrahedron (hT : IsTetrahedronMap R) (s : State X)
    (u : Fin 3 → Kˣ) (t' : State X) :
    (labels A t' = act6 (faceG012 u) (labels A (leftPath R s)) → faceG012 u = 1) ∧
      (labels A t' = act6 (faceG245 u) (labels A (leftPath R s)) → faceG245 u = 1) :=
  ⟨fun ht' ↦ faceG012_residual_right A R hdet h s u t' (hT s ▸ ht'),
    fun ht' ↦ faceG245_residual_left A R hdet h s u t' ht'⟩

end Face

/-! ### Global stabilizers of the test families -/

/-- The global stabilizer of a family: gauge elements mapping every label tuple of the family to
a label tuple of the family. -/
def GlobalStab (A : X → Matrix (Fin 2) (Fin 2) K) (g : Gauge6 K) : Prop :=
  ∀ t : State X, ∃ t' : State X, labels A t' = act6 g (labels A t)

/-- A gauge element whose two left scalars and two right scalars agree on every slot is
trivial. -/
theorem eq_one_of_scalar_slots {g : Gauge6 K}
    (hl : ∀ i, (lsc g i 0 : K) = lsc g i 1) (hr : ∀ i, (rsc g i 0 : K) = rsc g i 1) : g = 1 := by
  have r0 : ((g.1 0 : Kˣ) : K) = (g.1 1 : Kˣ) := hr 0
  have l1 : (((g.1 0)⁻¹ : Kˣ) : K) = ((1 : Kˣ) : K) := hl 1
  have r1 : ((g.2 0 : Kˣ) : K) = (g.1 2 : Kˣ) := hr 1
  have l2 : (((g.1 1)⁻¹ : Kˣ) : K) = (((g.1 2)⁻¹ : Kˣ) : K) := hl 2
  have r2 : ((g.2 1 : Kˣ) : K) = (g.2 2 : Kˣ) := hr 2
  have r3 : ((1 : Kˣ) : K) = (g.1 3 : Kˣ) := hr 3
  have l4 : (((g.2 1)⁻¹ : Kˣ) : K) = (((g.1 3)⁻¹ : Kˣ) : K) := hl 4
  have r4 : ((1 : Kˣ) : K) = (g.2 3 : Kˣ) := hr 4
  have e0 : g.1 0 = 1 := inv_eq_one.mp (Units.ext l1)
  have e1 : g.1 1 = 1 := by rw [← Units.ext r0, e0]
  have e2 : g.1 2 = 1 := by
    have := inv_injective (Units.ext l2)
    rw [← this, e1]
  have f0 : g.2 0 = 1 := by rw [Units.ext r1, e2]
  have e3 : g.1 3 = 1 := (Units.ext r3).symm
  have f1 : g.2 1 = 1 := by
    have := inv_injective (Units.ext l4)
    rw [this, e3]
  have f2 : g.2 2 = 1 := by rw [← Units.ext r2, f1]
  have f3 : g.2 3 = 1 := (Units.ext r4).symm
  obtain ⟨p, q⟩ := g
  have hp : p = 1 := by
    funext r; fin_cases r <;> assumption
  have hq : q = 1 := by
    funext r; fin_cases r <;> assumption
  rw [hp, hq]
  rfl

/-- The scalar pattern from two products. -/
private theorem scalars_of_products {u0 u1 v0 v1 : Kˣ}
    (hv : (u0 : K) * v0 = u0 * v1) (hu : (u0 : K) * v0 = u1 * v0) :
    (u0 : K) = u1 ∧ (v0 : K) = v1 :=
  ⟨mul_right_cancel₀ v0.ne_zero hu, mul_left_cancel₀ u0.ne_zero hv⟩

/-- The hyperplane family `[[b + c, b], [c, d]]` of `TGL2Birational` has trivial global
stabilizer. -/
theorem globalStab_birational {g : Gauge6 K} (hg : GlobalStab (TGL2Birational.block (K := K)) g) :
    g = 1 := by
  obtain ⟨t₁, h₁⟩ := hg (fun _ ↦ (1, 0, 1))
  obtain ⟨t₂, h₂⟩ := hg (fun _ ↦ (0, 1, 1))
  have key : ∀ i, (lsc g i 0 : K) = lsc g i 1 ∧ (rsc g i 0 : K) = rsc g i 1 := by
    intro i
    have e1 (r c : Fin 2) := congrFun (congrFun (congrFun h₁ i) r) c
    have e2 (r c : Fin 2) := congrFun (congrFun (congrFun h₂ i) r) c
    simp only [act6_apply, labels, TGL2Birational.block] at e1 e2
    have a1 := e1 0 0
    have b1 := e1 0 1
    have c1 := e1 1 0
    have a2 := e2 0 0
    have b2 := e2 0 1
    have c2 := e2 1 0
    simp at a1 b1 c1 a2 b2 c2
    exact scalars_of_products (by linear_combination -a1 + b1 + c1)
      (by linear_combination -a2 + b2 + c2)
  exact eq_one_of_scalar_slots (fun i ↦ (key i).1) (fun i ↦ (key i).2)

/-- The surface family `[[p, p - q], [q, 0]]` of `TGL2BirSurface2` has trivial global
stabilizer. -/
theorem globalStab_birSurface2 {g : Gauge6 K}
    (hg : GlobalStab (TGL2BirSurface2.block (K := K)) g) : g = 1 := by
  obtain ⟨t₁, h₁⟩ := hg (fun _ ↦ (1, 0))
  obtain ⟨t₂, h₂⟩ := hg (fun _ ↦ (1, 1))
  have key : ∀ i, (lsc g i 0 : K) = lsc g i 1 ∧ (rsc g i 0 : K) = rsc g i 1 := by
    intro i
    have e1 (r c : Fin 2) := congrFun (congrFun (congrFun h₁ i) r) c
    have e2 (r c : Fin 2) := congrFun (congrFun (congrFun h₂ i) r) c
    simp only [act6_apply, labels, TGL2BirSurface2.block] at e1 e2
    have a1 := e1 0 0
    have b1 := e1 0 1
    have c1 := e1 1 0
    have a2 := e2 0 0
    have b2 := e2 0 1
    have c2 := e2 1 0
    simp at a1 b1 c1 a2 b2 c2
    exact scalars_of_products (by linear_combination -a1 + b1 + c1)
      (by linear_combination -a2 + b2 + c2)
  exact eq_one_of_scalar_slots (fun i ↦ (key i).1) (fun i ↦ (key i).2)

/-- The Borel surface `[[1 + t + td, td], [0, d]]` of `TGL2BirSurface` has trivial global
stabilizer when `2 ≠ 0`. -/
theorem globalStab_birSurface (h2 : (2 : K) ≠ 0) {g : Gauge6 K}
    (hg : GlobalStab (TGL2BirSurface.block (K := K)) g) : g = 1 := by
  obtain ⟨t₁, h₁⟩ := hg (fun _ ↦ (0, 1))
  obtain ⟨t₂, h₂⟩ := hg (fun _ ↦ (1, 1))
  obtain ⟨t₃, h₃⟩ := hg (fun _ ↦ (1, 2))
  have key : ∀ i, (lsc g i 0 : K) = lsc g i 1 ∧ (rsc g i 0 : K) = rsc g i 1 := by
    intro i
    have e1 (r c : Fin 2) := congrFun (congrFun (congrFun h₁ i) r) c
    have e2 (r c : Fin 2) := congrFun (congrFun (congrFun h₂ i) r) c
    have e3 (r c : Fin 2) := congrFun (congrFun (congrFun h₃ i) r) c
    simp only [act6_apply, labels, TGL2BirSurface.block] at e1 e2 e3
    have a1 := e1 0 0
    have b1 := e1 0 1
    have d1 := e1 1 1
    have a2 := e2 0 0
    have b2 := e2 0 1
    have d2 := e2 1 1
    have a3 := e3 0 0
    have b3 := e3 0 1
    have d3 := e3 1 1
    norm_num at a1 b1 d1 a2 b2 d2 a3 b3 d3
    have hu0 := (lsc g i 0).ne_zero
    have hu1 := (lsc g i 1).ne_zero
    have hv1 := (rsc g i 1).ne_zero
    generalize (lsc g i 0 : K) = u0 at *
    generalize (lsc g i 1 : K) = u1 at *
    generalize (rsc g i 0 : K) = v0 at *
    generalize (rsc g i 1 : K) = v1 at *
    generalize (t₁ i).1 = x1 at *
    generalize (t₁ i).2 = y1 at *
    generalize (t₂ i).1 = x2 at *
    generalize (t₂ i).2 = y2 at *
    generalize (t₃ i).1 = x3 at *
    generalize (t₃ i).2 = y3 at *
    -- the image labels `(x, y)` satisfy `xy = b'`, `y = d'`, `1 + x + xy = a'`
    have hx1 : x1 = 0 := by
      have hd : y1 ≠ 0 := by rw [d1]; exact mul_ne_zero hu1 hv1
      exact b1.resolve_right hd
    have huv : u0 * v0 = 1 := by
      rw [hx1] at a1
      linear_combination -a1
    have k2 : x2 * u1 = u0 :=
      mul_right_cancel₀ hv1 (by rw [d2] at b2; linear_combination b2)
    have k3 : x3 * u1 = u0 :=
      mul_right_cancel₀ (mul_ne_zero h2 hv1) (by rw [d3] at b3; linear_combination b3)
    have hx : x3 = x2 := mul_right_cancel₀ hu1 (k3.trans k2.symm)
    have A2 : 1 + x2 + u0 * v1 = 3 := by linear_combination a2 - b2 + 3 * huv
    have A3 : 1 + x2 + 2 * (u0 * v1) = 4 := by linear_combination a3 - b3 - hx + 4 * huv
    have hw : u0 * v1 = 1 := by linear_combination A3 - A2
    have hr : x2 = 1 := by linear_combination A2 - hw
    rw [hr, one_mul] at k2
    exact ⟨k2.symm, mul_left_cancel₀ hu0 (huv.trans hw.symm)⟩
  exact eq_one_of_scalar_slots (fun i ↦ (key i).1) (fun i ↦ (key i).2)

end IntegrableSystems.Simplex.GaugeClass2
