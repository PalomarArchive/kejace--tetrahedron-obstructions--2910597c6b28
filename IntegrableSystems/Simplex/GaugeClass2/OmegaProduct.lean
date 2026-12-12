module

public import IntegrableSystems.Simplex.GaugeClass.Tetrahedron
public import IntegrableSystems.Simplex.TGL2BirCurve.StarRecovery

/-!
# The open set `Omega6` is gauge invariant and depends only on the six-factor product

`GaugeClass.Omega6 s` asks that the six blocks are invertible and that the blocks on the planes
`02, 03, 13` (slots `1, 3, 4`) have nonzero diagonal entries. On this set the six-factor product
determines the blocks up to the eight-torus `Gauge6` (`GaugeClass.exists_act6_of_prod6_eq`).

* `act6_apply`, `act6_eq_dg`: every slot of `act6 g s` is `diag(u) · s i · diag(v)` with explicit
  unit scalars `lsc g i`, `rsc g i`.
* `omega6_act6_iff`: `Omega6` is gauge invariant.
* `prod6_inv_row0`, `prod6_inv_col3`: row `0` and column `3` of the inverse product, for
  invertible blocks.
* `omega6_iff_prod6`: for invertible blocks, `Omega6 s` holds iff the product `M = prod6 s`
  satisfies `OmegaP M`: `(M₀₀, M₁₀) ≠ 0`, `(M₃₂, M₃₃) ≠ 0`, `((M⁻¹)₀₀, (M⁻¹)₀₁) ≠ 0` and
  `((M⁻¹)₂₃, (M⁻¹)₃₃) ≠ 0`. These four pairs are `a₁a₃`, `d₃d₄`, `d₁d₃`, `a₃a₄` times a nonzero
  vector, so the six diagonal conditions are read off the product. Hence `Omega6` is a union of
  fibres of the product (`omega6_of_prod6_eq`), and the six-factor uniqueness theorem may assume
  `Omega6` on either tuple (`exists_act6_of_prod6_eq'`, `prod6_eq_iff_act6'`).

This is the six-factor analogue of `GaugeClass.midDiag_iff_prod3`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass2

open Matrix GroupTetrahedronMaps RefactorizationPrinciple TrackT.LaxEmbeddingBridge
open TrackT.InvertibleLaxEmbedding GaugeClass

variable {K : Type*} [Field K]

/-! ### Entries of the gauge action -/

/-- The left diagonal scalars of slot `i` of `act6 g`. -/
def lsc (g : Gauge6 K) : Fin 6 → Fin 2 → Kˣ :=
  ![![1, 1], ![(g.1 0)⁻¹, 1], ![(g.1 1)⁻¹, (g.1 2)⁻¹], ![(g.2 0)⁻¹, 1],
    ![(g.2 1)⁻¹, (g.1 3)⁻¹], ![(g.2 2)⁻¹, (g.2 3)⁻¹]]

/-- The right diagonal scalars of slot `i` of `act6 g`. -/
def rsc (g : Gauge6 K) : Fin 6 → Fin 2 → Kˣ :=
  ![![g.1 0, g.1 1], ![g.2 0, g.1 2], ![g.2 1, g.2 2], ![1, g.1 3], ![1, g.2 3], ![1, 1]]

/-- Entrywise form of the gauge action. -/
theorem act6_apply (g : Gauge6 K) (s : Blocks K) (i : Fin 6) (r c : Fin 2) :
    act6 g s i r c = (lsc g i r : K) * s i r c * (rsc g i c : K) := by
  fin_cases i <;> fin_cases r <;> fin_cases c <;>
    simp [act6, lsc, rsc, mul_dg_apply_zero, mul_dg_apply_one, dg_mul_apply_zero,
      dg_mul_apply_one]

/-- Each slot of the gauge action is a two-sided diagonal multiplication. -/
theorem act6_eq_dg (g : Gauge6 K) (s : Blocks K) (i : Fin 6) :
    act6 g s i = dg (lsc g i 0 : K) (lsc g i 1 : K) * s i * dg (rsc g i 0 : K) (rsc g i 1 : K) := by
  ext r c
  rw [act6_apply, mul_dg_apply, dg_mul_apply]
  fin_cases r <;> fin_cases c <;> simp

theorem det_act6 (g : Gauge6 K) (s : Blocks K) (i : Fin 6) :
    (act6 g s i).det = ((lsc g i 0 : K) * (lsc g i 1 : K)) * (s i).det *
      ((rsc g i 0 : K) * (rsc g i 1 : K)) := by
  rw [act6_eq_dg, Matrix.det_mul, Matrix.det_mul, det_dg, det_dg]

private theorem unit_mul_mul_ne_zero {u v : Kˣ} {x : K} (hx : x ≠ 0) : (u : K) * x * v ≠ 0 :=
  mul_ne_zero (mul_ne_zero u.ne_zero hx) v.ne_zero

/-- The gauge action preserves `Omega6`. -/
theorem omega6_act6 {s : Blocks K} (hs : Omega6 s) (g : Gauge6 K) : Omega6 (act6 g s) where
  det_ne i := det_act6_ne_zero hs.det_ne g i
  d1₀ := by rw [act6_apply]; exact unit_mul_mul_ne_zero hs.d1₀
  d1₁ := by rw [act6_apply]; exact unit_mul_mul_ne_zero hs.d1₁
  d3₀ := by rw [act6_apply]; exact unit_mul_mul_ne_zero hs.d3₀
  d3₁ := by rw [act6_apply]; exact unit_mul_mul_ne_zero hs.d3₁
  d4₀ := by rw [act6_apply]; exact unit_mul_mul_ne_zero hs.d4₀
  d4₁ := by rw [act6_apply]; exact unit_mul_mul_ne_zero hs.d4₁

/-- `Omega6` is gauge invariant. -/
theorem omega6_act6_iff (g : Gauge6 K) (s : Blocks K) : Omega6 (act6 g s) ↔ Omega6 s := by
  refine ⟨fun h ↦ ?_, fun h ↦ omega6_act6 h g⟩
  have := omega6_act6 h g⁻¹
  rwa [act6_act6, inv_mul_cancel, act6_one] at this

/-! ### Row `0` and column `3` of the inverse product -/

/-- `d / det`. -/
def dl (M : Matrix (Fin 2) (Fin 2) K) : K := M 1 1 / M.det

/-- `b / det`. -/
def bt (M : Matrix (Fin 2) (Fin 2) K) : K := M 0 1 / M.det

/-- `a / det`. -/
def al (M : Matrix (Fin 2) (Fin 2) K) : K := M 0 0 / M.det

/-- The six-factor product of invertible blocks as a unit, through the carrier of invertible
blocks of `TGL2BirCurve.StarRecovery`. -/
private theorem inv_entry_eq {s : Blocks K} (hs : ∀ i, (s i).det ≠ 0) (i j : Fin 4) :
    (prod6 s)⁻¹ i j =
      ((canonicalProduct (TGL2BirCurve.unitFactor
        (Subtype.val : {M : Matrix (Fin 2) (Fin 2) K // M.det ≠ 0} → _) (fun x ↦ x.2))
        (fun k ↦ ⟨s k, hs k⟩))⁻¹).val i j := by
  rw [Matrix.coe_units_inv, TGL2BirCurve.val_canonicalProduct]
  rfl

/-- Row `0` of the inverse product: `(δ₀δ₁δ₃, -β₀δ₁δ₃, -β₁δ₃, -β₃)`. -/
theorem prod6_inv_row0 {s : Blocks K} (hs : ∀ i, (s i).det ≠ 0) (j : Fin 4) :
    (prod6 s)⁻¹ 0 j = ![dl (s 0) * dl (s 1) * dl (s 3), -bt (s 0) * dl (s 1) * dl (s 3),
      -bt (s 1) * dl (s 3), -bt (s 3)] j := by
  rw [inv_entry_eq hs, TGL2BirCurve.inverse_first_row]
  rfl

/-- Column `3` of the inverse product: `(-β₃, -α₃β₄, -α₃α₄β₅, α₃α₄α₅)`. -/
theorem prod6_inv_col3 {s : Blocks K} (hs : ∀ i, (s i).det ≠ 0) (i : Fin 4) :
    (prod6 s)⁻¹ i 3 = ![-bt (s 3), -al (s 3) * bt (s 4), -al (s 3) * al (s 4) * bt (s 5),
      al (s 3) * al (s 4) * al (s 5)] i := by
  rw [inv_entry_eq hs, TGL2BirCurve.inverse_last_column]
  rfl

/-- Column `0` of the product: `(a₀a₁a₃, c₀a₁a₃, c₁a₃, c₃)`. -/
theorem prod6_col0 (s : Blocks K) (i : Fin 4) :
    prod6 s i 0 = ![s 0 0 0 * s 1 0 0 * s 3 0 0, s 0 1 0 * s 1 0 0 * s 3 0 0,
      s 1 1 0 * s 3 0 0, s 3 1 0] i :=
  TGL2BirCurve.forward_first_column (X := Matrix (Fin 2) (Fin 2) K) id s i

/-- Row `3` of the product: `(c₃, d₃c₄, d₃d₄c₅, d₃d₄d₅)`. -/
theorem prod6_row3 (s : Blocks K) (j : Fin 4) :
    prod6 s 3 j = ![s 3 1 0, s 3 1 1 * s 4 1 0, s 3 1 1 * s 4 1 1 * s 5 1 0,
      s 3 1 1 * s 4 1 1 * s 5 1 1] j :=
  TGL2BirCurve.forward_last_row (X := Matrix (Fin 2) (Fin 2) K) id s j

/-! ### `Omega6` is a condition on the product -/

/-- The product condition equivalent to `Omega6` for invertible blocks. -/
def OmegaP (M : Matrix (Fin 4) (Fin 4) K) : Prop :=
  (M 0 0 ≠ 0 ∨ M 1 0 ≠ 0) ∧ (M 3 2 ≠ 0 ∨ M 3 3 ≠ 0) ∧ (M⁻¹ 0 0 ≠ 0 ∨ M⁻¹ 0 1 ≠ 0) ∧
    (M⁻¹ 2 3 ≠ 0 ∨ M⁻¹ 3 3 ≠ 0)

private theorem or_mul_ne_zero_iff {u x y : K} (h : x ≠ 0 ∨ y ≠ 0) :
    (u * x ≠ 0 ∨ u * y ≠ 0) ↔ u ≠ 0 := by
  constructor
  · rintro (h' | h') hu <;> exact h' (by rw [hu, zero_mul])
  · intro hu
    rcases h with h | h
    · exact Or.inl (mul_ne_zero hu h)
    · exact Or.inr (mul_ne_zero hu h)

/-- An invertible block has a nonzero first column. -/
theorem col0_ne_zero {M : Matrix (Fin 2) (Fin 2) K} (h : M.det ≠ 0) : M 0 0 ≠ 0 ∨ M 1 0 ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  rw [Matrix.det_fin_two, hc.1, hc.2]
  ring

/-- An invertible block has a nonzero last row. -/
theorem row1_ne_zero {M : Matrix (Fin 2) (Fin 2) K} (h : M.det ≠ 0) : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  rw [Matrix.det_fin_two, hc.1, hc.2]
  ring

private theorem dl_bt_ne_zero {M : Matrix (Fin 2) (Fin 2) K} (h : M.det ≠ 0) :
    dl M ≠ 0 ∨ -bt M ≠ 0 := by
  by_contra hc
  push Not at hc
  have h1 : M 1 1 = 0 := by
    have := hc.1
    rw [dl, div_eq_zero_iff] at this
    exact this.resolve_right h
  have h2 : M 0 1 = 0 := by
    have := hc.2
    rw [neg_eq_zero, bt, div_eq_zero_iff] at this
    exact this.resolve_right h
  apply h
  rw [Matrix.det_fin_two, h1, h2]
  ring

private theorem bt_al_ne_zero {M : Matrix (Fin 2) (Fin 2) K} (h : M.det ≠ 0) :
    -bt M ≠ 0 ∨ al M ≠ 0 := by
  by_contra hc
  push Not at hc
  have h1 : M 0 1 = 0 := by
    have := hc.1
    rw [neg_eq_zero, bt, div_eq_zero_iff] at this
    exact this.resolve_right h
  have h2 : M 0 0 = 0 := by
    have := hc.2
    rw [al, div_eq_zero_iff] at this
    exact this.resolve_right h
  apply h
  rw [Matrix.det_fin_two, h1, h2]
  ring

theorem dl_ne_zero_iff {M : Matrix (Fin 2) (Fin 2) K} (h : M.det ≠ 0) : dl M ≠ 0 ↔ M 1 1 ≠ 0 := by
  rw [dl, div_ne_zero_iff]
  exact ⟨fun h' ↦ h'.1, fun h' ↦ ⟨h', h⟩⟩

theorem al_ne_zero_iff {M : Matrix (Fin 2) (Fin 2) K} (h : M.det ≠ 0) : al M ≠ 0 ↔ M 0 0 ≠ 0 := by
  rw [al, div_ne_zero_iff]
  exact ⟨fun h' ↦ h'.1, fun h' ↦ ⟨h', h⟩⟩

/-- For invertible blocks, `Omega6` is the product condition `OmegaP`. -/
theorem omega6_iff_prod6 {s : Blocks K} (hs : ∀ i, (s i).det ≠ 0) :
    Omega6 s ↔ OmegaP (prod6 s) := by
  have e1 : (prod6 s 0 0 ≠ 0 ∨ prod6 s 1 0 ≠ 0) ↔ s 1 0 0 * s 3 0 0 ≠ 0 := by
    rw [prod6_col0, prod6_col0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show s 0 0 0 * s 1 0 0 * s 3 0 0 = (s 1 0 0 * s 3 0 0) * s 0 0 0 by ring,
      show s 0 1 0 * s 1 0 0 * s 3 0 0 = (s 1 0 0 * s 3 0 0) * s 0 1 0 by ring]
    exact or_mul_ne_zero_iff (col0_ne_zero (hs 0))
  have e2 : (prod6 s 3 2 ≠ 0 ∨ prod6 s 3 3 ≠ 0) ↔ s 3 1 1 * s 4 1 1 ≠ 0 := by
    rw [prod6_row3, prod6_row3]
    simp only [Matrix.cons_val]
    exact or_mul_ne_zero_iff (row1_ne_zero (hs 5))
  have e3 : ((prod6 s)⁻¹ 0 0 ≠ 0 ∨ (prod6 s)⁻¹ 0 1 ≠ 0) ↔ dl (s 1) * dl (s 3) ≠ 0 := by
    rw [prod6_inv_row0 hs, prod6_inv_row0 hs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show dl (s 0) * dl (s 1) * dl (s 3) = (dl (s 1) * dl (s 3)) * dl (s 0) by ring,
      show -bt (s 0) * dl (s 1) * dl (s 3) = (dl (s 1) * dl (s 3)) * -bt (s 0) by ring]
    exact or_mul_ne_zero_iff (dl_bt_ne_zero (hs 0))
  have e4 : ((prod6 s)⁻¹ 2 3 ≠ 0 ∨ (prod6 s)⁻¹ 3 3 ≠ 0) ↔ al (s 3) * al (s 4) ≠ 0 := by
    rw [prod6_inv_col3 hs, prod6_inv_col3 hs]
    simp only [Matrix.cons_val]
    rw [show -al (s 3) * al (s 4) * bt (s 5) = (al (s 3) * al (s 4)) * -bt (s 5) by ring]
    exact or_mul_ne_zero_iff (bt_al_ne_zero (hs 5))
  rw [OmegaP, e1, e2, e3, e4, mul_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff,
    mul_ne_zero_iff, dl_ne_zero_iff (hs 1), dl_ne_zero_iff (hs 3), al_ne_zero_iff (hs 3),
    al_ne_zero_iff (hs 4)]
  constructor
  · intro h
    exact ⟨⟨h.d1₀, h.d3₀⟩, ⟨h.d3₁, h.d4₁⟩, ⟨h.d1₁, h.d3₁⟩, ⟨h.d3₀, h.d4₀⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, -⟩, ⟨-, h6⟩⟩
    exact ⟨hs, h1, h5, h2, h3, h6, h4⟩

/-- `Omega6` is a union of fibres of the product on invertible six-tuples. -/
theorem omega6_of_prod6_eq {s s' : Blocks K} (hs : Omega6 s) (hs' : ∀ i, (s' i).det ≠ 0)
    (h : prod6 s' = prod6 s) : Omega6 s' := by
  rw [omega6_iff_prod6 hs', h]
  exact (omega6_iff_prod6 hs.det_ne).mp hs

/-- The six-factor uniqueness theorem with `Omega6` imposed on the other tuple. -/
theorem exists_act6_of_prod6_eq' {s s' : Blocks K} (hs : ∀ i, (s i).det ≠ 0)
    (hs' : Omega6 s') (h : prod6 s' = prod6 s) : ∃ g : Gauge6 K, s' = act6 g s :=
  exists_act6_of_prod6_eq (omega6_of_prod6_eq hs' hs h.symm) hs'.det_ne h

/-- On invertible six-tuples with product in `OmegaP`, equal products iff same gauge orbit. -/
theorem prod6_eq_iff_act6' {s s' : Blocks K} (hs : ∀ i, (s i).det ≠ 0)
    (hs' : ∀ i, (s' i).det ≠ 0) (hP : OmegaP (prod6 s)) :
    prod6 s' = prod6 s ↔ ∃ g : Gauge6 K, s' = act6 g s :=
  prod6_eq_iff_act6 ((omega6_iff_prod6 hs).mpr hP) hs'

end IntegrableSystems.Simplex.GaugeClass2
