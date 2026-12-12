module

public import IntegrableSystems.Simplex.GaugeClass2.OmegaProduct

/-!
# Partial gauge lemmas on the vertex stars

The full gauge theorem `GaugeClass.exists_act6_of_prod6_eq` needs the open set `Omega6`. Four
pieces of the product need much less: column `0` and row `3` of `M = prod6 s`, row `0` and
column `3` of `M⁻¹`. Each of them determines one row or column of the three blocks on a vertex
star (first star: slots `0, 1, 3`; last star: slots `3, 4, 5`), up to the restriction of the
gauge action `act6` to that data, which only involves two of the eight gauge scalars:

* `RowRel Star.last 1` (bottom rows `(c, d)` of the last star, scalars `p₃, q₃`): from row `3` of
  `M`, when `d₃ d₄ ≠ 0` (`gaugeLemma_lastRow`);
* `ColRel Star.first 0` (left columns `(a, c)` of the first star, scalars `p₀, q₀`): from column `0`
  of `M`, when `a₁ a₃ ≠ 0` (`gaugeLemma_firstCol`);
* `FirstInvRel` (`d / det` and `b / det` on the first star, scalars `p₀, q₀`): from row `0` of
  `M⁻¹`, when `d₁ d₃ ≠ 0` (`gaugeLemma_firstInv`);
* `LastInvRel` (`a / det` and `b / det` on the last star, scalars `p₃, q₃`): from column `3` of
  `M⁻¹`, when `a₃ a₄ ≠ 0` (`gaugeLemma_lastInv`).

Each relation is stated as "the data of `s'` is the data of `act6 g s` for some `g : Gauge6 K`",
so it is the projection of the full gauge relation (`FullRel.rowRel`, …). On `Omega6` the full
relation holds (`gaugeLemma_full`); off `Omega6` the partial ones still do.

`GaugeLemma C Rel` packages "on invertible tuples with `C s`, equal products imply `Rel s s'`".
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass2

open Matrix GroupTetrahedronMaps RefactorizationPrinciple TrackT.LaxEmbeddingBridge
open TrackT.InvertibleLaxEmbedding GaugeClass

variable {K : Type*} [Field K]

/-- The slots of a region: all six slots, the first vertex star `{0, 1, 3}` (planes
`01, 02, 03`), or the last vertex star `{3, 4, 5}` (planes `03, 13, 23`). -/
inductive Star
  | all
  | first
  | last

/-- Membership of a slot in a region. -/
def Star.Mem : Star → Fin 6 → Prop
  | .all, _ => True
  | .first, i => i = 0 ∨ i = 1 ∨ i = 3
  | .last, i => i = 3 ∨ i = 4 ∨ i = 5

/-- On invertible tuples satisfying `C`, equal products imply the relation `Rel`. -/
def GaugeLemma (C : Blocks K → Prop) (Rel : Blocks K → Blocks K → Prop) : Prop :=
  ∀ s s' : Blocks K, (∀ i, (s i).det ≠ 0) → (∀ i, (s' i).det ≠ 0) → C s →
    prod6 s' = prod6 s → Rel s s'

theorem GaugeLemma.and {C₁ C₂ : Blocks K → Prop} {R₁ R₂ : Blocks K → Blocks K → Prop}
    (h₁ : GaugeLemma C₁ R₁) (h₂ : GaugeLemma C₂ R₂) :
    GaugeLemma (fun s ↦ C₁ s ∧ C₂ s) (fun s s' ↦ R₁ s s' ∧ R₂ s s') :=
  fun s s' hs hs' hC hp ↦ ⟨h₁ s s' hs hs' hC.1 hp, h₂ s s' hs hs' hC.2 hp⟩

/-! ### The relations -/

/-- The full gauge relation. -/
def FullRel (s s' : Blocks K) : Prop := ∃ g : Gauge6 K, s' = act6 g s

/-- Row `r` of the blocks of region `S` of `s'` is row `r` of `act6 g s`. -/
def RowRel (S : Star) (r : Fin 2) (s s' : Blocks K) : Prop :=
  ∃ g : Gauge6 K, ∀ i, S.Mem i → ∀ c, s' i r c = act6 g s i r c

/-- Column `c` of the blocks of region `S` of `s'` is column `c` of `act6 g s`. -/
def ColRel (S : Star) (c : Fin 2) (s s' : Blocks K) : Prop :=
  ∃ g : Gauge6 K, ∀ i, S.Mem i → ∀ r, s' i r c = act6 g s i r c

/-- The pairs `(d / det, b / det)` on the first star of `s'` are those of `act6 g s`. -/
def FirstInvRel (s s' : Blocks K) : Prop :=
  ∃ g : Gauge6 K, ∀ i, Star.first.Mem i → dl (s' i) = dl (act6 g s i) ∧ bt (s' i) = bt (act6 g s i)

/-- The pairs `(a / det, b / det)` on the last star of `s'` are those of `act6 g s`. -/
def LastInvRel (s s' : Blocks K) : Prop :=
  ∃ g : Gauge6 K, ∀ i, Star.last.Mem i → al (s' i) = al (act6 g s i) ∧ bt (s' i) = bt (act6 g s i)

theorem FullRel.rowRel {s s' : Blocks K} (h : FullRel s s') (S : Star) (r : Fin 2) :
    RowRel S r s s' := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨g, fun _ _ _ ↦ rfl⟩

theorem FullRel.colRel {s s' : Blocks K} (h : FullRel s s') (S : Star) (c : Fin 2) :
    ColRel S c s s' := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨g, fun _ _ _ ↦ rfl⟩

theorem FullRel.firstInvRel {s s' : Blocks K} (h : FullRel s s') : FirstInvRel s s' := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨g, fun _ _ ↦ ⟨rfl, rfl⟩⟩

theorem FullRel.lastInvRel {s s' : Blocks K} (h : FullRel s s') : LastInvRel s s' := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨g, fun _ _ ↦ ⟨rfl, rfl⟩⟩

/-! ### The ratios under the gauge -/

theorem dl_act6 (g : Gauge6 K) (s : Blocks K) (i : Fin 6) :
    dl (act6 g s i) = dl (s i) / ((lsc g i 0 : K) * (rsc g i 0 : K)) := by
  rw [dl, dl, act6_apply, det_act6]
  have := (lsc g i 0).ne_zero
  have := (lsc g i 1).ne_zero
  have := (rsc g i 0).ne_zero
  have := (rsc g i 1).ne_zero
  by_cases hd : (s i).det = 0
  · simp [hd]
  · field_simp

theorem bt_act6 (g : Gauge6 K) (s : Blocks K) (i : Fin 6) :
    bt (act6 g s i) = bt (s i) / ((lsc g i 1 : K) * (rsc g i 0 : K)) := by
  rw [bt, bt, act6_apply, det_act6]
  have := (lsc g i 0).ne_zero
  have := (lsc g i 1).ne_zero
  have := (rsc g i 0).ne_zero
  have := (rsc g i 1).ne_zero
  by_cases hd : (s i).det = 0
  · simp [hd]
  · field_simp

theorem al_act6 (g : Gauge6 K) (s : Blocks K) (i : Fin 6) :
    al (act6 g s i) = al (s i) / ((lsc g i 1 : K) * (rsc g i 1 : K)) := by
  rw [al, al, act6_apply, det_act6]
  have := (lsc g i 0).ne_zero
  have := (lsc g i 1).ne_zero
  have := (rsc g i 0).ne_zero
  have := (rsc g i 1).ne_zero
  by_cases hd : (s i).det = 0
  · simp [hd]
  · field_simp

/-! ### The gauge lemmas -/

/-- On `Omega6` the full gauge relation holds. -/
theorem gaugeLemma_full : GaugeLemma (K := K) Omega6 FullRel :=
  fun _ _ _ hs' hC hp ↦ exists_act6_of_prod6_eq hC hs' hp

/-- The gauge with `p₃ = u`, `q₃ = v` and all other scalars `1`. -/
def gLast (u v : Kˣ) : Gauge6 K := (![1, 1, 1, u], ![1, 1, 1, v])

/-- The gauge with `p₀ = u`, `q₀ = v` and all other scalars `1`. -/
def gFirst (u v : Kˣ) : Gauge6 K := (![u, 1, 1, 1], ![v, 1, 1, 1])

/-- Row `3` of the product determines the bottom rows of the last star up to `(p₃, q₃)`. -/
theorem gaugeLemma_lastRow :
    GaugeLemma (K := K) (fun s ↦ s 3 1 1 ≠ 0 ∧ s 4 1 1 ≠ 0) (RowRel .last 1) := by
  rintro s s' hs - ⟨h3, h4⟩ hp
  have e (j : Fin 4) := congrArg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M 3 j) hp
  simp only [prod6_row3] at e
  have e0 : s' 3 1 0 = s 3 1 0 := e 0
  have e1 : s' 3 1 1 * s' 4 1 0 = s 3 1 1 * s 4 1 0 := e 1
  have e2 : s' 3 1 1 * s' 4 1 1 * s' 5 1 0 = s 3 1 1 * s 4 1 1 * s 5 1 0 := e 2
  have e3 : s' 3 1 1 * s' 4 1 1 * s' 5 1 1 = s 3 1 1 * s 4 1 1 * s 5 1 1 := e 3
  have hx : s 3 1 1 * s 4 1 1 ≠ 0 := mul_ne_zero h3 h4
  have hx' : s' 3 1 1 * s' 4 1 1 ≠ 0 := by
    intro h0
    rcases row1_ne_zero (hs 5) with h5 | h5
    · exact mul_ne_zero hx h5 (by rw [← e2, h0, zero_mul])
    · exact mul_ne_zero hx h5 (by rw [← e3, h0, zero_mul])
  have h3' : s' 3 1 1 ≠ 0 := left_ne_zero_of_mul hx'
  have h4' : s' 4 1 1 ≠ 0 := right_ne_zero_of_mul hx'
  refine ⟨gLast (Units.mk0 (s' 3 1 1 / s 3 1 1) (div_ne_zero h3' h3))
    (Units.mk0 (s' 3 1 1 * s' 4 1 1 / (s 3 1 1 * s 4 1 1)) (div_ne_zero hx' hx)), ?_⟩
  rintro i (rfl | rfl | rfl) c <;> fin_cases c <;>
    simp only [act6_apply, lsc, rsc, gLast] <;> simp <;> (try field_simp) <;>
    first | exact e0 | linear_combination e1 | linear_combination e2 | linear_combination e3

/-- Column `0` of the product determines the left columns of the first star up to `(p₀, q₀)`. -/
theorem gaugeLemma_firstCol :
    GaugeLemma (K := K) (fun s ↦ s 1 0 0 ≠ 0 ∧ s 3 0 0 ≠ 0) (ColRel .first 0) := by
  rintro s s' hs - ⟨h1, h3⟩ hp
  have e (i : Fin 4) := congrArg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M i 0) hp
  simp only [prod6_col0] at e
  have e0 : s' 0 0 0 * s' 1 0 0 * s' 3 0 0 = s 0 0 0 * s 1 0 0 * s 3 0 0 := e 0
  have e1 : s' 0 1 0 * s' 1 0 0 * s' 3 0 0 = s 0 1 0 * s 1 0 0 * s 3 0 0 := e 1
  have e2 : s' 1 1 0 * s' 3 0 0 = s 1 1 0 * s 3 0 0 := e 2
  have e3 : s' 3 1 0 = s 3 1 0 := e 3
  have hx : s 1 0 0 * s 3 0 0 ≠ 0 := mul_ne_zero h1 h3
  have hx' : s' 1 0 0 * s' 3 0 0 ≠ 0 := by
    intro h0
    rcases col0_ne_zero (hs 0) with h5 | h5
    · exact mul_ne_zero h5 hx (by rw [← mul_assoc, ← e0, mul_assoc, h0, mul_zero])
    · exact mul_ne_zero h5 hx (by rw [← mul_assoc, ← e1, mul_assoc, h0, mul_zero])
  have h1' : s' 1 0 0 ≠ 0 := left_ne_zero_of_mul hx'
  have h3' : s' 3 0 0 ≠ 0 := right_ne_zero_of_mul hx'
  refine ⟨gFirst (Units.mk0 (s 1 0 0 * s 3 0 0 / (s' 1 0 0 * s' 3 0 0)) (div_ne_zero hx hx'))
    (Units.mk0 (s 3 0 0 / s' 3 0 0) (div_ne_zero h3 h3')), ?_⟩
  rintro i (rfl | rfl | rfl) r <;> fin_cases r <;>
    simp only [act6_apply, lsc, rsc, gFirst] <;> simp <;> (try field_simp) <;>
    first | exact e3 | linear_combination e0 | linear_combination e1 | linear_combination e2

/-- Row `0` of the inverse product determines `(d / det, b / det)` on the first star up to
`(p₀, q₀)`. -/
theorem gaugeLemma_firstInv :
    GaugeLemma (K := K) (fun s ↦ s 1 1 1 ≠ 0 ∧ s 3 1 1 ≠ 0) FirstInvRel := by
  rintro s s' hs hs' ⟨h1, h3⟩ hp
  have e (j : Fin 4) := congrArg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M⁻¹ 0 j) hp
  simp only [prod6_inv_row0 hs, prod6_inv_row0 hs'] at e
  have e0 : dl (s' 0) * dl (s' 1) * dl (s' 3) = dl (s 0) * dl (s 1) * dl (s 3) := e 0
  have e1' : -bt (s' 0) * dl (s' 1) * dl (s' 3) = -bt (s 0) * dl (s 1) * dl (s 3) := e 1
  have e2' : -bt (s' 1) * dl (s' 3) = -bt (s 1) * dl (s 3) := e 2
  have e3' : -bt (s' 3) = -bt (s 3) := e 3
  have e1 : bt (s' 0) * dl (s' 1) * dl (s' 3) = bt (s 0) * dl (s 1) * dl (s 3) := by
    linear_combination -e1'
  have e2 : bt (s' 1) * dl (s' 3) = bt (s 1) * dl (s 3) := by linear_combination -e2'
  have e3 : bt (s' 3) = bt (s 3) := neg_injective e3'
  have hx : dl (s 1) * dl (s 3) ≠ 0 :=
    mul_ne_zero ((dl_ne_zero_iff (hs 1)).mpr h1) ((dl_ne_zero_iff (hs 3)).mpr h3)
  have hx' : dl (s' 1) * dl (s' 3) ≠ 0 := by
    intro h0
    rcases (dl_bt_ne_zero' (hs 0)) with h6 | h6
    · exact mul_ne_zero h6 hx (by rw [← mul_assoc, ← e0, mul_assoc, h0, mul_zero])
    · exact mul_ne_zero h6 hx (by rw [← mul_assoc, ← e1, mul_assoc, h0, mul_zero])
  have h1' : dl (s' 1) ≠ 0 := left_ne_zero_of_mul hx'
  have h3' : dl (s' 3) ≠ 0 := right_ne_zero_of_mul hx'
  have h3'' : dl (s 3) ≠ 0 := right_ne_zero_of_mul hx
  have h1'' : dl (s 1) ≠ 0 := left_ne_zero_of_mul hx
  refine ⟨gFirst (Units.mk0 (dl (s' 1) * dl (s' 3) / (dl (s 1) * dl (s 3))) (div_ne_zero hx' hx))
    (Units.mk0 (dl (s' 3) / dl (s 3)) (div_ne_zero h3' h3'')), ?_⟩
  rintro i (rfl | rfl | rfl) <;> simp only [dl_act6, bt_act6, lsc, rsc, gFirst] <;>
    refine ⟨?_, ?_⟩ <;> simp <;> (try field_simp) <;>
    first | exact e3 | linear_combination e0 | linear_combination e1 | linear_combination e2
where
  dl_bt_ne_zero' {M : Matrix (Fin 2) (Fin 2) K} (h : M.det ≠ 0) : dl M ≠ 0 ∨ bt M ≠ 0 := by
    by_contra hc
    push Not at hc
    apply h
    have h1 : M 1 1 = 0 := by
      have := hc.1
      rw [dl, div_eq_zero_iff] at this
      exact this.resolve_right h
    have h2 : M 0 1 = 0 := by
      have := hc.2
      rw [bt, div_eq_zero_iff] at this
      exact this.resolve_right h
    rw [Matrix.det_fin_two, h1, h2]
    ring

/-- Column `3` of the inverse product determines `(a / det, b / det)` on the last star up to
`(p₃, q₃)`. -/
theorem gaugeLemma_lastInv :
    GaugeLemma (K := K) (fun s ↦ s 3 0 0 ≠ 0 ∧ s 4 0 0 ≠ 0) LastInvRel := by
  rintro s s' hs hs' ⟨h3, h4⟩ hp
  have e (i : Fin 4) := congrArg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M⁻¹ i 3) hp
  simp only [prod6_inv_col3 hs, prod6_inv_col3 hs'] at e
  have e0' : -bt (s' 3) = -bt (s 3) := e 0
  have e1' : -al (s' 3) * bt (s' 4) = -al (s 3) * bt (s 4) := e 1
  have e2' : -al (s' 3) * al (s' 4) * bt (s' 5) = -al (s 3) * al (s 4) * bt (s 5) := e 2
  have e0 : bt (s' 3) = bt (s 3) := neg_injective e0'
  have e1 : al (s' 3) * bt (s' 4) = al (s 3) * bt (s 4) := by linear_combination -e1'
  have e2 : al (s' 3) * al (s' 4) * bt (s' 5) = al (s 3) * al (s 4) * bt (s 5) := by
    linear_combination -e2'
  have e3 : al (s' 3) * al (s' 4) * al (s' 5) = al (s 3) * al (s 4) * al (s 5) := e 3
  have hx : al (s 3) * al (s 4) ≠ 0 :=
    mul_ne_zero ((al_ne_zero_iff (hs 3)).mpr h3) ((al_ne_zero_iff (hs 4)).mpr h4)
  have hx' : al (s' 3) * al (s' 4) ≠ 0 := by
    intro h0
    rcases bt_al_ne_zero' (hs 5) with h6 | h6
    · exact mul_ne_zero hx h6 (by rw [← e2, h0, zero_mul])
    · exact mul_ne_zero hx h6 (by rw [← e3, h0, zero_mul])
  have h3' : al (s' 3) ≠ 0 := left_ne_zero_of_mul hx'
  have h3'' : al (s 3) ≠ 0 := left_ne_zero_of_mul hx
  have h4' : al (s' 4) ≠ 0 := right_ne_zero_of_mul hx'
  have h4'' : al (s 4) ≠ 0 := right_ne_zero_of_mul hx
  refine ⟨gLast (Units.mk0 (al (s 3) / al (s' 3)) (div_ne_zero h3'' h3'))
    (Units.mk0 (al (s 3) * al (s 4) / (al (s' 3) * al (s' 4))) (div_ne_zero hx hx')), ?_⟩
  rintro i (rfl | rfl | rfl) <;> simp only [al_act6, bt_act6, lsc, rsc, gLast] <;>
    refine ⟨?_, ?_⟩ <;> simp <;> (try field_simp) <;>
    first | exact e0 | linear_combination e1 | linear_combination e2 | linear_combination e3
where
  bt_al_ne_zero' {M : Matrix (Fin 2) (Fin 2) K} (h : M.det ≠ 0) : bt M ≠ 0 ∨ al M ≠ 0 := by
    by_contra hc
    push Not at hc
    apply h
    have h1 : M 0 1 = 0 := by
      have := hc.1
      rw [bt, div_eq_zero_iff] at this
      exact this.resolve_right h
    have h2 : M 0 0 = 0 := by
      have := hc.2
      rw [al, div_eq_zero_iff] at this
      exact this.resolve_right h
    rw [Matrix.det_fin_two, h1, h2]
    ring

end IntegrableSystems.Simplex.GaugeClass2
