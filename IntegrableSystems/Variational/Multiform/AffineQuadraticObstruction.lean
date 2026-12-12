module

public import IntegrableSystems.Variational.Multiform.QuadraticWaveObstruction

/-!
# Every stationary affine-quadratic BKP action is constant

Scaled full-support BKP solutions separate the linear and quadratic parts of an
action's first variation. Over a field with `2 ≠ 0`, the previously proved wave
span then forces both parts to vanish off shell. For actual density coboundaries,
the constant terms cancel, so the action is identically zero.
-/

@[expose] public section

namespace IntegrableSystems.Variational.Multiform.AffineQuadraticObstruction

open OppositePairThreeForm QuadraticWaveObstruction

variable {K : Type*} [Field K]

/-- The BKP face equation is homogeneous of degree two. -/
theorem bkp_smul (t : K) (q : Fin 8 → K) : bkp (t • q) = t ^ 2 * bkp q := by
  simp only [bkp, IntegrableSystems.CubeType.miwa, Pi.smul_apply, smul_eq_mul]
  ring

/-- Scalar multiples preserve all eight BKP equations. -/
theorem bkpField_smul (t : K) (f : CubeField K) (h : BKP f) : BKP (t • f) := by
  constructor
  · intro i
    change bkp (lowerMap i (t • f)) = 0
    rw [map_smul, bkp_smul]
    change t ^ 2 * bkp (lower f i) = 0
    rw [h.1 i, mul_zero]
  · intro i
    change bkp (upperMap i (t • f)) = 0
    rw [map_smul, bkp_smul]
    change t ^ 2 * bkp (upper f i) = 0
    rw [h.2 i, mul_zero]

/-- Nonzero scalar multiples preserve the full-support chart. -/
theorem fullSupport_smul (t : K) (ht : t ≠ 0) (f : CubeField K) (h : FullSupport f) :
    FullSupport (t • f) := fun i ↦ mul_ne_zero ht (h i)

/-- An arbitrary polynomial action of degree at most two. -/
def affineQuadratic (B : Bilinear K) (L : CubeField K →ₗ[K] K) (c : K)
    (f : CubeField K) : K := quadratic B f + L f + c

/-- Its unrestricted first variation; the constant coefficient does not contribute. -/
def affineVariation (B : Bilinear K) (L : CubeField K →ₗ[K] K)
    (f η : CubeField K) : K := variation B f η + L η

/-- Stationarity at every full-support BKP solution, with independent vertex variations. -/
def StationaryAffine (B : Bilinear K) (L : CubeField K →ₗ[K] K) : Prop :=
  ∀ f, FullSupport f → BKP f → ∀ η, affineVariation B L f η = 0

/-- The quadratic corner is homogeneous of degree one in the background. -/
theorem variation_smul (B : Bilinear K) (f η : CubeField K) (t : K) :
    variation B (t • f) η = t * variation B f η := by
  simp [variation, map_smul, LinearMap.smul_apply, mul_add]

/-- Comparing a solution and twice that solution separates the two parts of a corner. -/
theorem separated_corner (h₂ : (2 : K) ≠ 0) (B : Bilinear K)
    (L : CubeField K →ₗ[K] K) (h : StationaryAffine B L)
    (f : CubeField K) (hf : FullSupport f) (hb : BKP f) (η : CubeField K) :
    variation B f η = 0 ∧ L η = 0 := by
  have h₁ := h f hf hb η
  have h₂f := h (2 • f) (fullSupport_smul 2 h₂ f hf) (bkpField_smul 2 f hb) η
  simp only [affineVariation, variation_smul] at h₁ h₂f
  constructor
  · linear_combination h₂f - h₁
  · linear_combination 2 * h₁ - h₂f

/-- The linear coefficient of any stationary affine-quadratic action is zero. -/
theorem linear_eq_zero_of_stationary (h₂ : (2 : K) ≠ 0) (B : Bilinear K)
    (L : CubeField K →ₗ[K] K) (h : StationaryAffine B L) : L = 0 := by
  apply LinearMap.ext
  intro η
  exact (separated_corner h₂ B L h (planeWave (fun _ ↦ 1))
    (planeWave_fullSupport _ (fun _ ↦ one_ne_zero)) (planeWave_bkp _) η).2

/-- The homogeneous quadratic part is also stationary on the full-support BKP chart. -/
theorem quadratic_stationary_of_affine (h₂ : (2 : K) ≠ 0) (B : Bilinear K)
    (L : CubeField K →ₗ[K] K) (h : StationaryAffine B L) : StationaryQuadratic B :=
  fun f hf hb η ↦ (separated_corner h₂ B L h f hf hb η).1

/-- Exact classification of stationary actions of degree at most two. -/
theorem stationaryAffine_iff (h₂ : (2 : K) ≠ 0) (B : Bilinear K)
    (L : CubeField K →ₗ[K] K) :
    StationaryAffine B L ↔ L = 0 ∧ ∀ f, quadratic B f = 0 := by
  constructor
  · intro h
    exact ⟨linear_eq_zero_of_stationary h₂ B L h,
      quadratic_eq_zero_of_stationary h₂ B (quadratic_stationary_of_affine h₂ B L h)⟩
  · rintro ⟨rfl, h⟩
    have hb := (stationaryQuadratic_iff h₂ B).2 h
    simpa only [StationaryAffine, StationaryQuadratic, affineVariation,
      LinearMap.zero_apply, add_zero] using hb

/-- A stationary affine-quadratic action equals its constant coefficient everywhere. -/
theorem affineQuadratic_eq_constant (h₂ : (2 : K) ≠ 0) (B : Bilinear K)
    (L : CubeField K →ₗ[K] K) (h : StationaryAffine B L) (c : K) (f : CubeField K) :
    affineQuadratic B L c f = c := by
  obtain ⟨hL, hB⟩ := (stationaryAffine_iff h₂ B L).1 h
  simp [affineQuadratic, hL, hB]

/-- Exact degree-at-most-two variation identity, with the constant coefficient retained. -/
theorem affineQuadratic_variation (B : Bilinear K) (L : CubeField K →ₗ[K] K)
    (c : K) (f η : CubeField K) (t : K) :
    affineQuadratic B L c (f + t • η) =
      affineQuadratic B L c f + t * affineVariation B L f η + t ^ 2 * quadratic B η := by
  simp only [affineQuadratic, affineVariation, quadratic_variation, map_add, map_smul,
    smul_eq_mul]
  ring

/-- Constancy off shell is also sufficient for stationarity. -/
theorem stationaryAffine_of_constant (h₂ : (2 : K) ≠ 0) (B : Bilinear K)
    (L : CubeField K →ₗ[K] K) (c : K)
    (h : ∀ f, affineQuadratic B L c f = c) : StationaryAffine B L := by
  intro f _ _ η
  have hp := affineQuadratic_variation B L c f η 1
  have hm := affineQuadratic_variation B L c f η (-1)
  rw [h, h] at hp hm
  have hv : (2 : K) * affineVariation B L f η = 0 := by
    linear_combination -hp + hm
  exact (mul_eq_zero.mp hv).resolve_left h₂

/-- The exact action-level characterization, including an arbitrary constant coefficient. -/
theorem stationaryAffine_iff_constant (h₂ : (2 : K) ≠ 0) (B : Bilinear K)
    (L : CubeField K →ₗ[K] K) (c : K) :
    StationaryAffine B L ↔ ∀ f, affineQuadratic B L c f = c :=
  ⟨fun h f ↦ affineQuadratic_eq_constant h₂ B L h c f,
    stationaryAffine_of_constant h₂ B L c⟩

/-- The linear part of the actual oriented eight-face density coboundary. -/
def linearCoboundary (L : Fin 4 → ((Fin 8 → K) →ₗ[K] K)) : CubeField K →ₗ[K] K :=
  ((L 0).comp (upperMap 0) - (L 0).comp (lowerMap 0)) -
  ((L 1).comp (upperMap 1) - (L 1).comp (lowerMap 1)) +
  ((L 2).comp (upperMap 2) - (L 2).comp (lowerMap 2)) -
  ((L 3).comp (upperMap 3) - (L 3).comp (lowerMap 3))

/-- An arbitrary degree-at-most-two face density. -/
def faceDensity (B : CubeBilinear K) (L : (Fin 8 → K) →ₗ[K] K) (c : K)
    (q : Fin 8 → K) : K := B q q + L q + c

/-- The actual eight-face action for four independent affine-quadratic densities. -/
def affineCubeAction (B : Fin 4 → CubeBilinear K)
    (L : Fin 4 → ((Fin 8 → K) →ₗ[K] K)) (c : Fin 4 → K) (f : CubeField K) : K :=
  (faceDensity (B 0) (L 0) (c 0) (upper f 0) -
      faceDensity (B 0) (L 0) (c 0) (lower f 0)) -
  (faceDensity (B 1) (L 1) (c 1) (upper f 1) -
      faceDensity (B 1) (L 1) (c 1) (lower f 1)) +
  (faceDensity (B 2) (L 2) (c 2) (upper f 2) -
      faceDensity (B 2) (L 2) (c 2) (lower f 2)) -
  (faceDensity (B 3) (L 3) (c 3) (upper f 3) -
      faceDensity (B 3) (L 3) (c 3) (lower f 3))

/-- Face constants cancel exactly, leaving the bilinear and linear pullback coboundaries. -/
theorem affineCubeAction_eq (B : Fin 4 → CubeBilinear K)
    (L : Fin 4 → ((Fin 8 → K) →ₗ[K] K)) (c : Fin 4 → K) (f : CubeField K) :
    affineCubeAction B L c f =
      affineQuadratic (bilinearCoboundary B) (linearCoboundary L) 0 f := by
  simp only [affineCubeAction, faceDensity, affineQuadratic, quadratic,
    bilinearCoboundary, linearCoboundary, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.compl₁₂_apply, lowerMap, upperMap]
  dsimp
  ring

/-- No variationally nontrivial density coboundary of degree at most two is stationary
on every full-support BKP solution, even with independent coefficients on the four triples. -/
theorem affine_cube_stationary_iff_action_zero (h₂ : (2 : K) ≠ 0)
    (B : Fin 4 → CubeBilinear K) (L : Fin 4 → ((Fin 8 → K) →ₗ[K] K)) (c : Fin 4 → K) :
    StationaryAffine (bilinearCoboundary B) (linearCoboundary L) ↔
      ∀ f, affineCubeAction B L c f = 0 := by
  simpa only [affineCubeAction_eq] using
    stationaryAffine_iff_constant h₂ (bilinearCoboundary B) (linearCoboundary L) 0

/-- The exact algebraic affine variation is the actual directional derivative over normed fields. -/
theorem hasDerivAt_affineQuadratic {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (B : Bilinear 𝕜) (L : CubeField 𝕜 →ₗ[𝕜] 𝕜) (c : 𝕜) (f η : CubeField 𝕜) :
    HasDerivAt (fun t : 𝕜 ↦ affineQuadratic B L c (f + t • η))
      (affineVariation B L f η) 0 := by
  have h := HasDerivAt.add
    (HasDerivAt.add (hasDerivAt_const (0 : 𝕜) (affineQuadratic B L c f))
      (HasDerivAt.mul_const (hasDerivAt_id (0 : 𝕜)) (affineVariation B L f η)))
    (HasDerivAt.mul_const (hasDerivAt_pow 2 (0 : 𝕜)) (quadratic B η))
  simpa [affineQuadratic_variation] using! h

/-- The affine density coboundary's stationarity condition is its actual first variation. -/
theorem hasDerivAt_affineCubeAction {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (B : Fin 4 → CubeBilinear 𝕜) (L : Fin 4 → ((Fin 8 → 𝕜) →ₗ[𝕜] 𝕜))
    (c : Fin 4 → 𝕜) (f η : CubeField 𝕜) :
    HasDerivAt (fun t : 𝕜 ↦ affineCubeAction B L c (f + t • η))
      (affineVariation (bilinearCoboundary B) (linearCoboundary L) f η) 0 := by
  simpa only [affineCubeAction_eq] using
    hasDerivAt_affineQuadratic (bilinearCoboundary B) (linearCoboundary L) 0 f η

end IntegrableSystems.Variational.Multiform.AffineQuadraticObstruction
