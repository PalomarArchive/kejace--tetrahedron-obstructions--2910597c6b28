module

public import IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3

/-!
# Exact pointwise fibres of shape D

The source is Chirkov–Konstantinou-Rizos, arXiv:2403.17070, §3,
equation `corr-D`. Each output pivot is either a unit, with the literal
source quotient, or zero, with explicit compatibility and free remaining
coordinates. This classifies field-valued points, not prime ideals.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.ShapeDFibres

open LocalTetrahedron3x3

variable {K : Type*} [Field K]

/-- A nonzero first factor, or a free second factor when the target is zero. -/
abbrev FactorParameters (q : K) := Kˣ ⊕ {_c : K // q = 0}

/-- Explicit two-factor solutions on the two disjoint pivot branches. -/
def factorValue (q : K) : FactorParameters q → K × K
  | .inl a => (a, q / a)
  | .inr c => (0, c.val)

/-- Both branches satisfy their product equation. -/
theorem factorValue_valid (q : K) (p : FactorParameters q) :
    (factorValue q p).1 * (factorValue q p).2 = q := by
  cases p with
  | inl a => simp [factorValue, mul_div_cancel₀, a.ne_zero]
  | inr c => simpa [factorValue] using c.property.symm

/-- Every product solution belongs to one explicit pivot branch. -/
theorem factorValue_surjective (q a b : K) (h : a * b = q) :
    ∃ p : FactorParameters q, factorValue q p = (a, b) := by
  by_cases ha : a = 0
  · exact ⟨.inr ⟨b, by simpa [ha] using h.symm⟩, by simp [factorValue, ha]⟩
  · refine ⟨.inl (Units.mk0 a ha), ?_⟩
    simp [factorValue, ← h, ha]

/-- The disjoint branch parameter is uniquely determined by its two factors. -/
theorem factorValue_injective (q : K) : Function.Injective (factorValue q) := by
  intro p p' h
  cases p with
  | inl a =>
      cases p' with
      | inl b =>
          apply congrArg Sum.inl
          apply Units.ext
          exact congrArg Prod.fst h
      | inr b =>
          exact (a.ne_zero (congrArg Prod.fst h)).elim
  | inr a =>
      cases p' with
      | inl b =>
          exact (b.ne_zero (congrArg Prod.fst h).symm).elim
      | inr b =>
          apply congrArg Sum.inr
          apply Subtype.ext
          exact congrArg Prod.snd h

/-- A common unit pivot, or two free factors when both targets vanish. -/
abbrev SharedParameters (q r : K) := Kˣ ⊕ {_c : K × K // q = 0 ∧ r = 0}

/-- The common pivot followed by its two partner factors. -/
def sharedValue (q r : K) : SharedParameters q r → K × K × K
  | .inl a => (a, q / a, r / a)
  | .inr c => (0, c.val.1, c.val.2)

/-- The common-pivot branches satisfy both product equations. -/
theorem sharedValue_valid (q r : K) (p : SharedParameters q r) :
    (sharedValue q r p).2.1 * (sharedValue q r p).1 = q ∧
      (sharedValue q r p).2.2 * (sharedValue q r p).1 = r := by
  cases p with
  | inl a => simp [sharedValue, a.ne_zero]
  | inr c => simpa [sharedValue] using And.intro c.property.1.symm c.property.2.symm

/-- Every pair of equations with a shared pivot belongs to one explicit branch. -/
theorem sharedValue_surjective (q r a b c : K) (hq : b * a = q) (hr : c * a = r) :
    ∃ p : SharedParameters q r, sharedValue q r p = (a, b, c) := by
  by_cases ha : a = 0
  · refine ⟨.inr ⟨(b, c), ?_⟩, by simp [sharedValue, ha]⟩
    simpa [ha] using And.intro hq.symm hr.symm
  · refine ⟨.inl (Units.mk0 a ha), ?_⟩
    simp [sharedValue, ← hq, ← hr, ha]

/-- The shared-pivot branch parameter is uniquely determined by its output. -/
theorem sharedValue_injective (q r : K) : Function.Injective (sharedValue q r) := by
  intro p p' h
  cases p with
  | inl a =>
      cases p' with
      | inl b =>
          apply congrArg Sum.inl
          apply Units.ext
          exact congrArg Prod.fst h
      | inr b => exact (a.ne_zero (congrArg Prod.fst h)).elim
  | inr a =>
      cases p' with
      | inl b => exact (b.ne_zero (congrArg Prod.fst h).symm).elim
      | inr b =>
          apply congrArg Sum.inr
          apply Subtype.ext
          exact congrArg Prod.snd h

/-- Free `u`, then the independent branches for source pivots `v₂`, `v₃`, and `w₃`. -/
abbrev Parameters (x y z t : Fin 3 → K) :=
  (Fin 3 → K) × FactorParameters (t 0 * x 1) × FactorParameters (t 0 * x 2) ×
    SharedParameters (t 1 * y 2) (t 2 * z 2)

/-- Four triples of output coordinates. -/
abbrev Output (K : Type*) := (Fin 3 → K) × (Fin 3 → K) × (Fin 3 → K) × (Fin 3 → K)

/-- Explicit output on all eight possible joint zero/nonzero pivot branches. -/
def param (x y z t : Fin 3 → K) (p : Parameters x y z t) : Output K :=
  let a := factorValue (t 0 * x 1) p.2.1
  let b := factorValue (t 0 * x 2) p.2.2.1
  let c := sharedValue (t 1 * y 2) (t 2 * z 2) p.2.2.2
  (p.1, ![x 0 * z 0, a.1, b.1], ![a.2, t 1 * y 1, c.1], ![b.2, c.2.1, c.2.2])

/-- Every branch parameter gives an actual shape-D local solution. -/
theorem param_solves (x y z t : Fin 3 → K) (p : Parameters x y z t) :
    LocalEquation shapeD x y z t (param x y z t p).1 (param x y z t p).2.1
      (param x y z t p).2.2.1 (param x y z t p).2.2.2 := by
  rw [localEquation_shapeD_iff]
  have hb := factorValue_valid (t 0 * x 2) p.2.2.1
  have hc := sharedValue_valid (t 1 * y 2) (t 2 * z 2) p.2.2.2
  exact ⟨rfl, factorValue_valid _ _, by simpa [param, mul_comm] using hb, rfl, hc.1, hc.2⟩

/-- Every actual local solution is obtained from the explicit branch parameters. -/
theorem reconstruct (x y z t : Fin 3 → K) (o : Output K)
    (h : LocalEquation shapeD x y z t o.1 o.2.1 o.2.2.1 o.2.2.2) :
    ∃ p : Parameters x y z t, param x y z t p = o := by
  rcases o with ⟨u, v, w, r⟩
  rcases (localEquation_shapeD_iff _ _ _ _ _ _ _ _).mp h with
    ⟨hv, ha, hb, hw, hc, hd⟩
  obtain ⟨a, hea⟩ := factorValue_surjective (t 0 * x 1) (v 1) (w 0) ha
  obtain ⟨b, heb⟩ := factorValue_surjective (t 0 * x 2) (v 2) (r 0)
    (by simpa [mul_comm] using hb)
  obtain ⟨c, hec⟩ := sharedValue_surjective (t 1 * y 2) (t 2 * z 2)
    (w 2) (r 1) (r 2) hc hd
  refine ⟨(u, a, b, c), ?_⟩
  simp only [param, hea, heb, hec, ← hv, ← hw]
  congr 1
  ext i <;> fin_cases i <;> rfl

/-- No two branch parameter tuples describe the same output. -/
theorem param_injective (x y z t : Fin 3 → K) : Function.Injective (param x y z t) := by
  intro p p' h
  have ha : factorValue (t 0 * x 1) p.2.1 = factorValue (t 0 * x 1) p'.2.1 :=
    congrArg (fun o : Output K ↦ (o.2.1 1, o.2.2.1 0)) h
  have hb : factorValue (t 0 * x 2) p.2.2.1 = factorValue (t 0 * x 2) p'.2.2.1 :=
    congrArg (fun o : Output K ↦ (o.2.1 2, o.2.2.2 0)) h
  have hc : sharedValue (t 1 * y 2) (t 2 * z 2) p.2.2.2 =
      sharedValue (t 1 * y 2) (t 2 * z 2) p'.2.2.2 :=
    congrArg (fun o : Output K ↦ (o.2.2.1 2, o.2.2.2 1, o.2.2.2 2)) h
  have hu : p.1 = p'.1 := congrArg (fun o : Output K ↦ o.1) h
  exact Prod.ext hu (Prod.ext (factorValue_injective _ ha)
    (Prod.ext (factorValue_injective _ hb) (sharedValue_injective _ _ hc)))

/-- Exact pointwise classification of every shape-D fibre over every field. -/
theorem solves_iff_unique_parameters (x y z t : Fin 3 → K) (o : Output K) :
    LocalEquation shapeD x y z t o.1 o.2.1 o.2.2.1 o.2.2.2 ↔
      ∃! p : Parameters x y z t, param x y z t p = o := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := reconstruct x y z t o h
    exact ⟨p, hp, fun p' hp' ↦ param_injective _ _ _ _ (hp'.trans hp.symm)⟩
  · rintro ⟨p, rfl, _⟩
    exact param_solves x y z t p

end IntegrableSystems.Simplex.TrackT.ShapeDFibres
