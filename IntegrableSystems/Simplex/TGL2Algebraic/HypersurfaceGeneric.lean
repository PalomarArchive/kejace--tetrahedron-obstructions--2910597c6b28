module

public import IntegrableSystems.Simplex.TGL2Algebraic.Generic
public import IntegrableSystems.Simplex.TGL2Algebraic.HypersurfaceSlice

/-!
# The hypersurface family `[[a, γ (1 - a)], [c, d]]`: generic local uniqueness

For the three-parameter family of `HypersurfaceSlice.lean` over a field of characteristic
zero, with `Generically` as in `Generic.lean`:

* `generically_local_iff` (`γ ≠ 0`): for generic input `(x, y, z) ∈ K⁹`, all three blocks are
  invertible and the original local equation has exactly one solution among all candidate
  outputs, namely `localMap γ (x, y, z)`, whose blocks are again invertible.
* `rationalLocal γ`: the local map preserves rational dependence of labels on its domain.
  `HypersurfaceWitness.lean` uses it to pass from one rational witness to a generic
  tetrahedron discrepancy.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2Algebraic.Hypersurface

open MvPolynomial
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge

variable {σ K : Type*} [Field K]

/-- All nine entries depend rationally on `x` near `p`. -/
def RationalEntriesAt (p : σ → K) (M : (σ → K) → Entries K) : Prop :=
  (RationalAt p (fun x ↦ (M x).m11) ∧ RationalAt p (fun x ↦ (M x).m12) ∧
    RationalAt p (fun x ↦ (M x).m13)) ∧
  (RationalAt p (fun x ↦ (M x).m21) ∧ RationalAt p (fun x ↦ (M x).m22) ∧
    RationalAt p (fun x ↦ (M x).m23)) ∧
  (RationalAt p (fun x ↦ (M x).m31) ∧ RationalAt p (fun x ↦ (M x).m32) ∧
    RationalAt p (fun x ↦ (M x).m33))

/-- The entries of the reversed product are polynomial in the nine input coordinates. -/
theorem rationalEntriesAt_reverse {p : σ → K} (γ : K)
    {ax cx dx ay cy dy az cz dz : (σ → K) → K}
    (hax : RationalAt p ax) (hcx : RationalAt p cx) (hdx : RationalAt p dx)
    (hay : RationalAt p ay) (hcy : RationalAt p cy) (hdy : RationalAt p dy)
    (haz : RationalAt p az) (hcz : RationalAt p cz) (hdz : RationalAt p dz) :
    RationalEntriesAt p fun x ↦
      reverse γ ((ax x, cx x, dx x), (ay x, cy x, dy x), (az x, cz x, dz x)) := by
  simp only [RationalEntriesAt, reverse]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> rational_at

/-- The guard and the nine outputs of `solve` depend rationally on `x` near `p` when the nine
entries do and the guard does not vanish at `p`. -/
theorem rationalAt_solve {p : σ → K} {γ : K} {M : (σ → K) → Entries K}
    (hM : RationalEntriesAt p M) :
    RationalAt p (fun x ↦ (M x).guard γ) ∧
    ((M p).guard γ ≠ 0 →
      (RationalAt p (fun x ↦ (solve γ (M x)).1.1) ∧
        RationalAt p (fun x ↦ (solve γ (M x)).1.2.1) ∧
        RationalAt p (fun x ↦ (solve γ (M x)).1.2.2)) ∧
      (RationalAt p (fun x ↦ (solve γ (M x)).2.1.1) ∧
        RationalAt p (fun x ↦ (solve γ (M x)).2.1.2.1) ∧
        RationalAt p (fun x ↦ (solve γ (M x)).2.1.2.2)) ∧
      (RationalAt p (fun x ↦ (solve γ (M x)).2.2.1) ∧
        RationalAt p (fun x ↦ (solve γ (M x)).2.2.2.1) ∧
        RationalAt p (fun x ↦ (solve γ (M x)).2.2.2.2))) := by
  obtain ⟨⟨h11, h12, h13⟩, ⟨h21, h22, h23⟩, h31, h32, h33⟩ := hM
  have hΔ : RationalAt p fun x ↦ (M x).Δ := by
    simp only [Entries.Δ]
    rational_at
  have hN : RationalAt p fun x ↦ (M x).N := by
    simp only [Entries.N]
    rational_at
  have hP : RationalAt p fun x ↦ (M x).P := by
    simp only [Entries.P]
    rational_at
  have hE : RationalAt p fun x ↦ (M x).E := by
    simp only [Entries.E]
    rational_at
  have hG : RationalAt p fun x ↦ (M x).G := by
    simp only [Entries.G]
    rational_at
  have hF1 : RationalAt p fun x ↦ (M x).F1 γ := by
    simp only [Entries.F1]
    rational_at
  have hF2 : RationalAt p fun x ↦ (M x).F2 γ := by
    simp only [Entries.F2]
    rational_at
  have hF3 : RationalAt p fun x ↦ (M x).F3 γ := by
    simp only [Entries.F3]
    rational_at
  have hguard : RationalAt p fun x ↦ (M x).guard γ := by
    simp only [Entries.guard]
    rational_at
  refine ⟨hguard, fun h0 ↦ ?_⟩
  simp only [Entries.guard, mul_ne_zero_iff] at h0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hγ, e11⟩, eΔ⟩, eP⟩, eE⟩, eF1⟩, eF2⟩, eF3⟩, -⟩ := h0
  have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ
  have hc : RationalAt p fun _ ↦ γ := RationalAt.const p γ
  have hc2 : RationalAt p fun _ ↦ γ ^ 2 := RationalAt.const p (γ ^ 2)
  simp only [solve]
  exact ⟨⟨hF2.div ((hc2.mul hE).mul hΔ) (mul_ne_zero (mul_ne_zero hγ2 eE) eΔ),
      (hF2.mul h21).div (((hc2.mul hE).mul hΔ).mul h11)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hγ2 eE) eΔ) e11),
      hF1.div (hc.mul hE) (mul_ne_zero hγ eE)⟩,
    ⟨(((hc2.mul hE).mul hΔ).mul h11).div hF2 eF2, h31,
      hF3.div (((hc.mul hΔ).mul h11).mul hP)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hγ eΔ) e11) eP)⟩,
    (hc.mul hG).div hF1 eF1, ((((hc.mul hΔ).mul h11).mul hP).mul h32).div hF3 eF3,
    ((((hc.mul hΔ).mul h11).mul hP).mul h33).div hF3 eF3⟩

variable (σ) in
/-- Rational dependence of a label `(a, c, d)`: all three coordinates are rational. The local
map of the hypersurface family preserves it on its domain. -/
def rationalLocal (γ : K) : RationalLocal σ K (localMap γ) (Domain γ) where
  Rat p f := RationalAt p (fun x ↦ (f x).1) ∧ RationalAt p (fun x ↦ (f x).2.1) ∧
    RationalAt p (fun x ↦ (f x).2.2)
  map h₁ h₂ h₃ hdom :=
    (rationalAt_solve (rationalEntriesAt_reverse _ h₁.1 h₁.2.1 h₁.2.2 h₂.1 h₂.2.1 h₂.2.2
      h₃.1 h₃.2.1 h₃.2.2)).2 hdom
  domain h₁ h₂ h₃ hdom :=
    (rationalAt_solve (rationalEntriesAt_reverse _ h₁.1 h₁.2.1 h₁.2.2 h₂.1 h₂.2.1 h₂.2.2
      h₃.1 h₃.2.1 h₃.2.2)).1.nearAt_ne_zero hdom
  separated := by
    intro p f g hf hg hne
    by_cases h1 : (f p).1 = (g p).1
    · by_cases h2 : (f p).2.1 = (g p).2.1
      · have h3 : (f p).2.2 ≠ (g p).2.2 := fun h3 ↦ hne (Prod.ext h1 (Prod.ext h2 h3))
        exact (hf.2.2.nearAt_ne hg.2.2 h3).mono fun x hx he ↦
          hx (congrArg (fun t : Label K ↦ t.2.2) he)
      · exact (hf.2.1.nearAt_ne hg.2.1 h2).mono fun x hx he ↦
          hx (congrArg (fun t : Label K ↦ t.2.1) he)
    · exact (hf.1.nearAt_ne hg.1 h1).mono fun x hx he ↦ hx (congrArg Prod.fst he)

/-- The label with coordinates `x (i, 0), x (i, 1), x (i, 2)`. -/
def labelOf {ι : Type*} (x : ι × Fin 3 → K) (i : ι) : Label K := (x (i, 0), x (i, 1), x (i, 2))

/-- The input triple with coordinates `x`. -/
def coordTriple (x : Fin 3 × Fin 3 → K) : Triple (Label K) :=
  (labelOf x 0, labelOf x 1, labelOf x 2)

/-- The state with coordinates `x`. -/
def coordState (x : Fin 6 × Fin 3 → K) : State (Label K) := labelOf x

theorem ratState_coordState (γ : K) (p : Fin 6 × Fin 3 → K) :
    (rationalLocal (Fin 6 × Fin 3) γ).RatState p coordState :=
  fun k ↦ ⟨RationalAt.coord p (k, 0), RationalAt.coord p (k, 1), RationalAt.coord p (k, 2)⟩

/-- The guard of the local map as a polynomial in the nine input coordinates. -/
noncomputable def guardPoly (γ : K) : MvPolynomial (Fin 3 × Fin 3) K :=
  (reverse (C γ) ((X (0, 0), X (0, 1), X (0, 2)), (X (1, 0), X (1, 1), X (1, 2)),
    (X (2, 0), X (2, 1), X (2, 2)))).guard (C γ)

theorem eval_guardPoly (γ : K) (x : Fin 3 × Fin 3 → K) :
    eval x (guardPoly γ) = (reverse γ (coordTriple x)).guard γ := by
  simp [guardPoly, coordTriple, labelOf, reverse, Entries.guard, Entries.F3, Entries.F2,
    Entries.F1, Entries.G, Entries.E, Entries.Δ, Entries.N, Entries.P]

/-- The domain of the local map is the principal open set of `guardPoly`. -/
theorem domain_coordTriple_iff (γ : K) (x : Fin 3 × Fin 3 → K) :
    Domain γ (coordTriple x) ↔ eval x (guardPoly γ) ≠ 0 := by
  rw [eval_guardPoly]
  rfl

/-- In characteristic zero the guard is a nonzero polynomial for every `γ ≠ 0`: its value at
the input `((2, 0, 1), (1, 0, 1), (2, 0, 1))` is `12288 γ⁸`. -/
theorem guardPoly_ne_zero [CharZero K] {γ : K} (hγ : γ ≠ 0) : guardPoly γ ≠ 0 := by
  intro h
  have he := congrArg (eval fun i : Fin 3 × Fin 3 ↦
    (![![2, 0, 1], ![1, 0, 1], ![2, 0, 1]] : Fin 3 → Fin 3 → K) i.1 i.2) h
  rw [eval_guardPoly] at he
  simp only [coordTriple, labelOf, reverse, Entries.guard, Entries.F3, Entries.F2, Entries.F1,
    Entries.G, Entries.E, Entries.Δ, Entries.N, Entries.P, map_zero] at he
  have h8 : (12288 : K) * γ ^ 8 = 0 := by
    rw [← he]
    simp
    ring
  exact hγ (pow_eq_zero_iff (by norm_num) |>.mp ((mul_eq_zero.mp h8).resolve_left (by norm_num)))

/-- **Generic local uniqueness.** For `γ ≠ 0` over a field of characteristic zero and for
generic input, the three input blocks are invertible, the original local equation holds
exactly for the output `localMap γ` among all candidate outputs, and the three output blocks
are invertible. -/
theorem generically_local_iff [CharZero K] {γ : K} (hγ : γ ≠ 0) :
    Generically fun x : Fin 3 × Fin 3 → K ↦
      ((block γ (coordTriple x).1).det ≠ 0 ∧ (block γ (coordTriple x).2.1).det ≠ 0 ∧
        (block γ (coordTriple x).2.2).det ≠ 0) ∧
      (∀ q' : Triple (Label K),
        LocalEquation (block γ) (coordTriple x) q' ↔ q' = localMap γ (coordTriple x)) ∧
      ((block γ (localMap γ (coordTriple x)).1).det ≠ 0 ∧
        (block γ (localMap γ (coordTriple x)).2.1).det ≠ 0 ∧
        (block γ (localMap γ (coordTriple x)).2.2).det ≠ 0) :=
  ⟨guardPoly γ, guardPoly_ne_zero hγ, fun x hx ↦
    have hd := (domain_coordTriple_iff γ x).mpr hx
    ⟨det_ne_zero_of_domain γ _ hd, local_iff γ _ hd, localMap_det_ne_zero γ _ hd⟩⟩

end IntegrableSystems.Simplex.TGL2Algebraic.Hypersurface
