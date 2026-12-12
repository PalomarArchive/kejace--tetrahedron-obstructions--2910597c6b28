module

public import IntegrableSystems.Simplex.NSimplex.Recovery

/-!
# Relabelling edges by another coordinate type

The existing statements for `N = 2, 3, 4` index coordinates by `Fin 3`, `Fin 6` and `Fin 10`.
A bijection `ρ : Edge N → ι` with inverse `σ` transports supported maps, paths, products and
injectivity domains. These lemmas are used in `YangBaxter.lean`, `Tetrahedron.lean` and
`FourSimplex.lean`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.NSimplex

variable {N : ℕ} {X ι : Type*}

/-- A coordinate map `F` on `ι → X` that agrees with `R` on the relabelled star of `v` and is
the identity off it is the relabelled vertex step. -/
theorem step_comp (ρ : Edge N → ι) (R : (Fin N → X) → Fin N → X) (v : Fin (N + 1))
    (F : (ι → X) → ι → X) (y : ι → X)
    (hstar : ∀ m, F y (ρ (starEdge v m)) = R (fun m' ↦ y (ρ (starEdge v m'))) m)
    (hoff : ∀ e, ¬ Incident v e → F y (ρ e) = y (ρ e)) :
    step R v (y ∘ ρ) = F y ∘ ρ := by
  funext e
  by_cases h : Incident v e
  · rw [← starEdge_starIndex v e h, step_starEdge, Function.comp_apply, hstar]
    rfl
  · rw [step_of_not_incident R _ h, Function.comp_apply, Function.comp_apply, hoff e h]

theorem eq_of_comp_eq {ρ : Edge N → ι} {σ : ι → Edge N} (hρσ : ∀ i, ρ (σ i) = i)
    {a b : ι → X} (h : a ∘ ρ = b ∘ ρ) : a = b := by
  funext i
  have := congrFun h (σ i)
  simpa only [Function.comp_apply, hρσ] using this

/-- If both N-simplex paths are relabellings of two maps `A`, `B` on `ι → X`, then the
N-simplex equation is the identity `A = B`. -/
theorem isNSimplexMap_iff_of_relabel {ρ : Edge N → ι} {σ : ι → Edge N}
    (hρσ : ∀ i, ρ (σ i) = i) (hσρ : ∀ e, σ (ρ e) = e) (R : (Fin N → X) → Fin N → X)
    (A B : (ι → X) → ι → X) (hA : ∀ y, leftPath R (y ∘ ρ) = A y ∘ ρ)
    (hB : ∀ y, rightPath R (y ∘ ρ) = B y ∘ ρ) :
    IsNSimplexMap R ↔ ∀ y, A y = B y := by
  constructor
  · intro h y
    exact eq_of_comp_eq hρσ ((hA y).symm.trans ((h _).trans (hB y)))
  · intro h x
    have hx : x = (x ∘ σ) ∘ ρ := funext fun e ↦ by simp only [Function.comp_apply, hσρ]
    rw [hx, hA, hB, h]

/-- Injectivity of a relabelled product on the relabelled endpoint set. -/
theorem injOn_image_comp {M : Type*} {ρ : Edge N → ι} {C : (ι → X) → M} {D : State N X → M}
    (hD : ∀ z, D (z ∘ ρ) = C z) {U : Set (ι → X)} (hU : Set.InjOn C U) :
    Set.InjOn D ((fun z ↦ z ∘ ρ) '' U) := by
  rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ h
  rw [hD, hD] at h
  rw [hU hz₁ hz₂ h]

end IntegrableSystems.Simplex.NSimplex
