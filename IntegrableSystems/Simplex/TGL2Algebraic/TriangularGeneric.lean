module

public import IntegrableSystems.Simplex.TGL2Algebraic.TriangularWitness

/-!
# The triangular family `[[a, a - 1], [0, d]]`: generic local uniqueness and a generic
tetrahedron discrepancy

For the family `A_γ(a, d) = [[a, γ (1 - a)], [0, d]]` of `TriangularSlice.lean` over a field of
characteristic zero, with `Generically` as in `Generic.lean`:

* `generically_local_iff` (`γ ≠ 0`): for generic input `(x, y, z) ∈ K⁶`, all three blocks are
  invertible and the original local equation has exactly one solution among all candidate
  outputs, namely `localMap γ (x, y, z)`, whose blocks are again invertible.
* `generically_discrepancy` (`γ = -1`): for a generic state in `K¹²`, all eight local steps of
  the two tetrahedron paths lie in the domain of local uniqueness, and the two paths end at
  different states.
* `not_generically_tetrahedron` (`γ = -1`): the tetrahedron equation does not hold generically.

The second statement follows from the single rational witness of `TriangularWitness.lean` by
`RationalLocal.nearAt_discrepancy`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2Algebraic

open MvPolynomial
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge

variable {σ K : Type*} [Field K]

/-- The six outputs of the local map are rational wherever the six inputs are rational and
the input lies in the domain. -/
theorem RationalAt.localMap {p : σ → K} {γ : K} {ax dx ay dy az dz : (σ → K) → K}
    (hax : RationalAt p ax) (hdx : RationalAt p dx) (hay : RationalAt p ay)
    (hdy : RationalAt p dy) (haz : RationalAt p az) (hdz : RationalAt p dz)
    (hdom : Domain γ ((ax p, dx p), (ay p, dy p), (az p, dz p))) :
    (RationalAt p (fun x ↦ (localMap γ ((ax x, dx x), (ay x, dy x), (az x, dz x))).1.1) ∧
      RationalAt p (fun x ↦ (localMap γ ((ax x, dx x), (ay x, dy x), (az x, dz x))).1.2)) ∧
    (RationalAt p (fun x ↦ (localMap γ ((ax x, dx x), (ay x, dy x), (az x, dz x))).2.1.1) ∧
      RationalAt p (fun x ↦ (localMap γ ((ax x, dx x), (ay x, dy x), (az x, dz x))).2.1.2)) ∧
    (RationalAt p (fun x ↦ (localMap γ ((ax x, dx x), (ay x, dy x), (az x, dz x))).2.2.1) ∧
      RationalAt p (fun x ↦ (localMap γ ((ax x, dx x), (ay x, dy x), (az x, dz x))).2.2.2)) := by
  obtain ⟨-, h0dx, -, -, h0az, -, h1, h2, h3, h4⟩ :=
    (domain_iff γ (ax p) (dx p) (ay p) (dy p) (az p) (dz p)).mp hdom
  have hT : RationalAt p fun x ↦ az x * dx x := haz.mul hdx
  have hg1 : RationalAt p fun x ↦ g1 (dx x) (dy x) (az x) := by
    simp only [g1]
    rational_at
  have hg2 : RationalAt p fun x ↦ g2 (ax x) (dx x) (ay x) (dy x) (az x) := by
    simp only [g2]
    rational_at
  have hg3 : RationalAt p fun x ↦ g3 (ax x) (dx x) (ay x) (dy x) (az x) := by
    simp only [g3]
    rational_at
  have hg4 : RationalAt p fun x ↦ g4 γ (ax x) (dx x) (ay x) (dy x) (az x) := by
    simp only [g4]
    rational_at
  exact ⟨⟨hg2.div hT (mul_ne_zero h0az h0dx), hg1⟩,
    ⟨((hax.mul hay).mul hT).div hg2 h2, ((hdy.mul hdz).mul hg3).div hg4 h4⟩,
    hT.div hg1 h1, hg4.div hg3 h3⟩

variable (σ) in
/-- Rational dependence of a label `(a, d)`: both coordinates are rational. The local map of
the triangular family preserves it on its domain. -/
def rationalLocal (γ : K) : RationalLocal σ K (localMap γ) (Domain γ) where
  Rat p f := RationalAt p (fun x ↦ (f x).1) ∧ RationalAt p (fun x ↦ (f x).2)
  map h₁ h₂ h₃ hdom := RationalAt.localMap h₁.1 h₁.2 h₂.1 h₂.2 h₃.1 h₃.2 hdom
  domain := by
    intro p f₁ f₂ f₃ h₁ h₂ h₃ hdom
    obtain ⟨hax, hdx⟩ := h₁
    obtain ⟨hay, hdy⟩ := h₂
    obtain ⟨haz, hdz⟩ := h₃
    have hg : RationalAt p fun x ↦
        guard γ (f₁ x).1 (f₁ x).2 (f₂ x).1 (f₂ x).2 (f₃ x).1 (f₃ x).2 := by
      simp only [guard, g4, g3, g2, g1]
      rational_at
    exact hg.nearAt_ne_zero hdom
  separated := by
    intro p f g hf hg hne
    by_cases h1 : (f p).1 = (g p).1
    · have h2 : (f p).2 ≠ (g p).2 := fun h2 ↦ hne (Prod.ext h1 h2)
      exact (hf.2.nearAt_ne hg.2 h2).mono fun x hx he ↦ hx (congrArg Prod.snd he)
    · exact (hf.1.nearAt_ne hg.1 h1).mono fun x hx he ↦ hx (congrArg Prod.fst he)

/-- The input triple with coordinates `x`: label `i` is `(x (i, 0), x (i, 1))`. -/
def pairTriple (x : Fin 3 × Fin 2 → K) : Triple (Label K) :=
  ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)))

/-- The state with coordinates `x`: label `k` is `(x (k, 0), x (k, 1))`. -/
def pairState (x : Fin 6 × Fin 2 → K) : State (Label K) := fun k ↦ (x (k, 0), x (k, 1))

theorem ratState_pairState (γ : K) (p : Fin 6 × Fin 2 → K) :
    (rationalLocal (Fin 6 × Fin 2) γ).RatState p pairState :=
  fun k ↦ ⟨RationalAt.coord p (k, 0), RationalAt.coord p (k, 1)⟩

/-- The guard of the local map as a polynomial in the six input coordinates. -/
noncomputable def guardPoly (γ : K) : MvPolynomial (Fin 3 × Fin 2) K :=
  guard (C γ) (X (0, 0)) (X (0, 1)) (X (1, 0)) (X (1, 1)) (X (2, 0)) (X (2, 1))

theorem eval_guardPoly (γ : K) (x : Fin 3 × Fin 2 → K) :
    eval x (guardPoly γ) =
      guard γ (x (0, 0)) (x (0, 1)) (x (1, 0)) (x (1, 1)) (x (2, 0)) (x (2, 1)) := by
  simp [guardPoly, guard, g1, g2, g3, g4]

/-- The domain of the local map is the principal open set of `guardPoly`. -/
theorem domain_pairTriple_iff (γ : K) (x : Fin 3 × Fin 2 → K) :
    Domain γ (pairTriple x) ↔ eval x (guardPoly γ) ≠ 0 := by
  rw [eval_guardPoly]
  rfl

/-- In characteristic zero the guard is a nonzero polynomial for every `γ ≠ 0`: its value at
the input `((2, 1), (1, 1), (2, 1))` is `12 γ`. -/
theorem guardPoly_ne_zero [CharZero K] {γ : K} (hγ : γ ≠ 0) : guardPoly γ ≠ 0 := by
  intro h
  have he := congrArg (eval fun i : Fin 3 × Fin 2 ↦
    (![![2, 1], ![1, 1], ![2, 1]] : Fin 3 → Fin 2 → K) i.1 i.2) h
  rw [eval_guardPoly] at he
  simp only [guard, g1, g2, g3, g4, map_zero] at he
  norm_num at he
  exact hγ he

/-- **Generic local uniqueness.** For `γ ≠ 0` over a field of characteristic zero and for
generic input, the three input blocks are invertible, the original local equation holds
exactly for the output `localMap γ` among all candidate outputs, and the three output blocks
are invertible. -/
theorem generically_local_iff [CharZero K] {γ : K} (hγ : γ ≠ 0) :
    Generically fun x : Fin 3 × Fin 2 → K ↦
      ((block γ (pairTriple x).1).det ≠ 0 ∧ (block γ (pairTriple x).2.1).det ≠ 0 ∧
        (block γ (pairTriple x).2.2).det ≠ 0) ∧
      (∀ q' : Triple (Label K),
        LocalEquation (block γ) (pairTriple x) q' ↔ q' = localMap γ (pairTriple x)) ∧
      ((block γ (localMap γ (pairTriple x)).1).det ≠ 0 ∧
        (block γ (localMap γ (pairTriple x)).2.1).det ≠ 0 ∧
        (block γ (localMap γ (pairTriple x)).2.2).det ≠ 0) :=
  ⟨guardPoly γ, guardPoly_ne_zero hγ, fun x hx ↦
    have hd := (domain_pairTriple_iff γ x).mpr hx
    ⟨det_ne_zero_of_domain γ _ hd, local_iff hγ _ hd, localMap_det_ne_zero γ _ hd⟩⟩

variable (K)

/-- The coordinates of the witness state of `TriangularWitness.lean`. -/
def witnessPoint : Fin 6 × Fin 2 → K := fun i ↦
  if i.2 = 0 then (witness K i.1).1 else (witness K i.1).2

theorem pairState_witnessPoint : pairState (witnessPoint K) = witness K := by
  funext k
  simp [pairState, witnessPoint]

variable [CharZero K]

/-- Near the witness, all eight local steps of the two paths lie in the domain of local
uniqueness and the two paths end at different states. -/
theorem nearAt_discrepancy :
    NearAt (witnessPoint K) fun x ↦
      PathsDomain (localMap (-1 : K)) (Domain (-1 : K)) (pairState x) ∧
        leftPath (localMap (-1 : K)) (pairState x) ≠
          rightPath (localMap (-1 : K)) (pairState x) := by
  refine (rationalLocal (Fin 6 × Fin 2) (-1 : K)).nearAt_discrepancy
    (ratState_pairState _ _) ?_ ?_
  · rw [pairState_witnessPoint]
    exact pathsDomain_witness K
  · rw [pairState_witnessPoint]
    exact leftPath_ne_rightPath K

/-- **Generic tetrahedron discrepancy.** For a generic state of the family
`[[a, a - 1], [0, d]]`, all eight local steps of the two tetrahedron paths lie in the domain
of local uniqueness, and the two paths end at different states. -/
theorem generically_discrepancy :
    Generically fun x : Fin 6 × Fin 2 → K ↦
      PathsDomain (localMap (-1 : K)) (Domain (-1 : K)) (pairState x) ∧
        leftPath (localMap (-1 : K)) (pairState x) ≠
          rightPath (localMap (-1 : K)) (pairState x) :=
  (nearAt_discrepancy K).generically

/-- The tetrahedron equation is not a generic identity for the local map of the family
`[[a, a - 1], [0, d]]`. -/
theorem not_generically_tetrahedron :
    ¬ Generically fun x : Fin 6 × Fin 2 → K ↦
      leftPath (localMap (-1 : K)) (pairState x) = rightPath (localMap (-1 : K)) (pairState x) :=
  Generically.not_of_not ((generically_discrepancy K).mono fun _ hx ↦ hx.2)

end IntegrableSystems.Simplex.TGL2Algebraic
