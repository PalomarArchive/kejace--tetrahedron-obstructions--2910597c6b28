module

public import IntegrableSystems.Variational.Multiform.BooleanWaveSpan
public import IntegrableSystems.Variational.Multiform.OppositePairThreeForm
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Every stationary quadratic BKP action is variationally trivial

Multiplicative plane waves solve all eight τ-BKP face relations. Choosing their four
parameters from `1` and `2` yields a spanning family of full-support solutions when
`2 ≠ 0`. The first variation of a homogeneous quadratic action is linear in the
background. Hence stationarity on these solutions forces it to vanish off shell.
The conclusion is an identically zero action, not a zero density or zero bilinear form.
-/

@[expose] public section

namespace IntegrableSystems.Variational.Multiform.QuadraticWaveObstruction

open OppositePairThreeForm

variable {K : Type*} [Field K]

/-- Boolean vertices in the established sixteen-slot weight order. -/
def slot : Fin 16 → Fin 4 → Bool :=
  ![![false, false, false, false], ![true, false, false, false],
    ![false, true, false, false], ![false, false, true, false],
    ![false, false, false, true], ![true, true, false, false],
    ![true, false, true, false], ![true, false, false, true],
    ![false, true, true, false], ![false, true, false, true],
    ![false, false, true, true], ![true, true, true, false],
    ![true, true, false, true], ![true, false, true, true],
    ![false, true, true, true], ![true, true, true, true]]

/-- All Boolean vertices occur exactly once in the weight-order slot list. -/
theorem slot_bijective : Function.Bijective slot := by decide

/-- The explicit equivalence between weight-order slots and Boolean vertices. -/
noncomputable def slotEquiv : Fin 16 ≃ (Fin 4 → Bool) := Equiv.ofBijective slot slot_bijective

/-- Linear reindexing from Boolean cube fields to the existing sixteen-slot convention. -/
def reindex : ((Fin 4 → Bool) → K) →ₗ[K] CubeField K where
  toFun f := fun i ↦ f (slot i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Reindexing loses no vertex-field data. -/
theorem reindex_surjective : Function.Surjective (reindex (K := K)) :=
  fun f ↦ ⟨fun v ↦ f (slotEquiv.symm v),
    funext (fun i ↦ congrArg f (slotEquiv.symm_apply_apply i))⟩

/-- A multiplicative plane-wave cube with four arbitrary parameters. -/
def planeWave (r : Fin 4 → K) : CubeField K :=
  ![1, r 0, r 1, r 2, r 3, r 0 * r 1, r 0 * r 2, r 0 * r 3,
    r 1 * r 2, r 1 * r 3, r 2 * r 3, r 0 * r 1 * r 2, r 0 * r 1 * r 3,
    r 0 * r 2 * r 3, r 1 * r 2 * r 3, r 0 * r 1 * r 2 * r 3]

/-- The generic interpolation waves are exactly these plane waves in weight order. -/
theorem reindex_wave (sample : Fin 4 → Bool) :
    reindex (BooleanWaveSpan.wave (R := K) sample) =
      planeWave (fun i ↦ if sample i then 2 else 1) := by
  funext i
  fin_cases i
  all_goals simp [reindex, BooleanWaveSpan.wave, BooleanWaveSpan.localWave, slot, planeWave,
    Fin.prod_univ_succ, mul_assoc]

/-- Multiplicative plane waves solve all eight oriented τ-BKP equations. -/
theorem planeWave_bkp (r : Fin 4 → K) : BKP (planeWave r) := by
  constructor <;> intro i <;> fin_cases i
  all_goals dsimp [bkp, IntegrableSystems.CubeType.miwa, lower, upper, planeWave]
  all_goals ring

/-- Plane waves lie on the full-support chart whenever their four parameters are nonzero. -/
theorem planeWave_fullSupport (r : Fin 4 → K) (hr : ∀ i, r i ≠ 0) :
    FullSupport (planeWave r) := by
  simp [FullSupport, planeWave, Fin.forall_fin_succ, hr]

/-- The sixteen interpolation waves are full-support BKP solutions when `2 ≠ 0`. -/
theorem reindex_wave_valid (h₂ : (2 : K) ≠ 0) (sample : Fin 4 → Bool) :
    FullSupport (reindex (BooleanWaveSpan.wave (R := K) sample)) ∧
      BKP (reindex (BooleanWaveSpan.wave (R := K) sample)) := by
  rw [reindex_wave]
  exact ⟨planeWave_fullSupport _ (fun i ↦ by split_ifs <;> simp_all), planeWave_bkp _⟩

/-- Full-support BKP solutions already detect every linear functional on all sixteen vertices. -/
theorem linear_eq_zero_of_BKP (h₂ : (2 : K) ≠ 0) (L : CubeField K →ₗ[K] K)
    (h : ∀ f, FullSupport f → BKP f → L f = 0) : L = 0 := by
  have hc : L.comp reindex = 0 := BooleanWaveSpan.linear_eq_zero_of_waves _
    (fun sample ↦ h _ (reindex_wave_valid h₂ sample).1 (reindex_wave_valid h₂ sample).2)
  refine LinearMap.ext (fun f ↦ ?_)
  obtain ⟨v, rfl⟩ := reindex_surjective f
  exact congrArg (fun M : ((Fin 4 → Bool) → K) →ₗ[K] K ↦ M v) hc

/-- Any bilinear form on the full sixteen-vertex field space. -/
abbrev Bilinear (K : Type*) [Field K] := CubeField K →ₗ[K] CubeField K →ₗ[K] K

/-- The homogeneous quadratic action determined by a bilinear form; symmetry is unnecessary. -/
def quadratic (B : Bilinear K) (f : CubeField K) : K := B f f

/-- Its unrestricted first variation, linear in the background and in the variation. -/
def variation (B : Bilinear K) (f η : CubeField K) : K := B f η + B η f

/-- The background-linear functional for a fixed variation. -/
def backgroundCorner (B : Bilinear K) (η : CubeField K) : CubeField K →ₗ[K] K :=
  B.flip η + B η

/-- Stationarity on every full-support BKP solution. -/
def StationaryQuadratic (B : Bilinear K) : Prop :=
  ∀ f, FullSupport f → BKP f → ∀ η, variation B f η = 0

/-- Exact quadratic variation identity for every bilinear action. -/
theorem quadratic_variation (B : Bilinear K) (f η : CubeField K) (t : K) :
    quadratic B (f + t • η) = quadratic B f + t * variation B f η + t ^ 2 * quadratic B η := by
  simp only [quadratic, variation, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Stationarity on BKP solutions forces every background-linear corner to vanish identically. -/
theorem variation_eq_zero_of_stationary (h₂ : (2 : K) ≠ 0) (B : Bilinear K)
    (h : StationaryQuadratic B) (f η : CubeField K) : variation B f η = 0 := by
  have hz := linear_eq_zero_of_BKP h₂ (backgroundCorner B η)
    (fun g hg hb ↦ h g hg hb η)
  exact congrArg (fun L : CubeField K →ₗ[K] K ↦ L f) hz

/-- No homogeneous quadratic action can be both nonzero off shell and stationary on every
full-support BKP solution. The field characteristic need only be different from two. -/
theorem quadratic_eq_zero_of_stationary (h₂ : (2 : K) ≠ 0) (B : Bilinear K)
    (h : StationaryQuadratic B) (f : CubeField K) : quadratic B f = 0 := by
  have hv := variation_eq_zero_of_stationary h₂ B h f f
  exact (mul_eq_zero.mp (show (2 : K) * quadratic B f = 0 by
    simpa only [variation, quadratic, two_mul] using hv)).resolve_left h₂

/-- Stationarity on the BKP chart is equivalent to the quadratic action vanishing everywhere. -/
theorem stationaryQuadratic_iff (h₂ : (2 : K) ≠ 0) (B : Bilinear K) :
    StationaryQuadratic B ↔ ∀ f, quadratic B f = 0 := by
  constructor
  · exact fun h f ↦ quadratic_eq_zero_of_stationary h₂ B h f
  · intro h f _ _ η
    have hv := quadratic_variation B f η 1
    simpa [h] using hv.symm

/-- Linear restriction to one of the four lower cubic faces. -/
def lowerMap (i : Fin 4) : CubeField K →ₗ[K] (Fin 8 → K) where
  toFun f := lower f i
  map_add' f g := by funext j; fin_cases i <;> fin_cases j <;> rfl
  map_smul' t f := by funext j; fin_cases i <;> fin_cases j <;> rfl

/-- Linear restriction to the matching translated cubic face. -/
def upperMap (i : Fin 4) : CubeField K →ₗ[K] (Fin 8 → K) where
  toFun f := upper f i
  map_add' f g := by funext j; fin_cases i <;> fin_cases j <;> rfl
  map_smul' t f := by funext j; fin_cases i <;> fin_cases j <;> rfl

/-- An unrestricted homogeneous quadratic density on an eight-vertex face. -/
abbrev CubeBilinear (K : Type*) [Field K] :=
  (Fin 8 → K) →ₗ[K] (Fin 8 → K) →ₗ[K] K

/-- Four possibly different oriented face densities, allowing arbitrary fixed direction parameters. -/
def cubeAction (B : Fin 4 → CubeBilinear K) (f : CubeField K) : K :=
  (B 0 (upper f 0) (upper f 0) - B 0 (lower f 0) (lower f 0)) -
  (B 1 (upper f 1) (upper f 1) - B 1 (lower f 1) (lower f 1)) +
  (B 2 (upper f 2) (upper f 2) - B 2 (lower f 2) (lower f 2)) -
  (B 3 (upper f 3) (upper f 3) - B 3 (lower f 3) (lower f 3))

/-- The bilinear form whose diagonal is the oriented eight-face coboundary. -/
def bilinearCoboundary (B : Fin 4 → CubeBilinear K) : Bilinear K :=
  ((B 0).compl₁₂ (upperMap 0) (upperMap 0) -
      (B 0).compl₁₂ (lowerMap 0) (lowerMap 0)) -
  ((B 1).compl₁₂ (upperMap 1) (upperMap 1) -
      (B 1).compl₁₂ (lowerMap 1) (lowerMap 1)) +
  ((B 2).compl₁₂ (upperMap 2) (upperMap 2) -
      (B 2).compl₁₂ (lowerMap 2) (lowerMap 2)) -
  ((B 3).compl₁₂ (upperMap 3) (upperMap 3) -
      (B 3).compl₁₂ (lowerMap 3) (lowerMap 3))

/-- The abstract quadratic action is literally the specified density coboundary. -/
theorem cubeAction_eq_quadratic (B : Fin 4 → CubeBilinear K) (f : CubeField K) :
    cubeAction B f = quadratic (bilinearCoboundary B) f := rfl

/-- Exact all-quadratic exclusion: unrestricted stationarity on the BKP chart holds precisely
for density coboundaries whose action is zero on every field, including fields off shell.
This permits nonzero densities with variationally trivial coboundary. -/
theorem cube_stationary_iff_action_zero (h₂ : (2 : K) ≠ 0)
    (B : Fin 4 → CubeBilinear K) :
    StationaryQuadratic (bilinearCoboundary B) ↔ ∀ f, cubeAction B f = 0 := by
  simpa only [cubeAction_eq_quadratic] using stationaryQuadratic_iff h₂ (bilinearCoboundary B)

/-- For normed coefficient fields this algebraic variation is the actual directional derivative. -/
theorem hasDerivAt_quadratic {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (B : Bilinear 𝕜) (f η : CubeField 𝕜) :
    HasDerivAt (fun t : 𝕜 ↦ quadratic B (f + t • η)) (variation B f η) 0 := by
  have h := HasDerivAt.add
    (HasDerivAt.add (hasDerivAt_const (0 : 𝕜) (quadratic B f))
      (HasDerivAt.mul_const (hasDerivAt_id (0 : 𝕜)) (variation B f η)))
    (HasDerivAt.mul_const (hasDerivAt_pow 2 (0 : 𝕜)) (quadratic B η))
  simpa [quadratic_variation] using! h

/-- The first variation used in the exclusion is the derivative of the actual eight-face action. -/
theorem hasDerivAt_cubeAction {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (B : Fin 4 → CubeBilinear 𝕜) (f η : CubeField 𝕜) :
    HasDerivAt (fun t : 𝕜 ↦ cubeAction B (f + t • η))
      (variation (bilinearCoboundary B) f η) 0 := by
  simpa only [cubeAction_eq_quadratic] using hasDerivAt_quadratic (bilinearCoboundary B) f η

end IntegrableSystems.Variational.Multiform.QuadraticWaveObstruction
