module

public import IntegrableSystems.Variational.Multiform.DilogOppositePairVariation

/-!
# Actual eight-face action and rational corner tangents for the opposite-pair ansatz

The coefficient arrays are shared by opposite faces. Primitive anchors are
allowed separately on each local branch. No branch constants or closure values
are identified by these derivative theorems.
-/

@[expose] public section

namespace IntegrableSystems.Variational.Multiform.DilogCubeVariation

open OppositePairThreeForm QuadraticWaveObstruction
  DilogOppositePairVariation
open scoped BigOperators

/-- Restrict to the upper (true) or lower (false) face in one coordinate direction. -/
def faceRestriction (i : Fin 4) (b : Bool) (f : CubeField ℝ) : Fin 8 → ℝ :=
  if b then upper f i else lower f i

/-- The same actual restriction as a linear map. -/
noncomputable def faceMap (i : Fin 4) (b : Bool) : CubeField ℝ →ₗ[ℝ] (Fin 8 → ℝ) :=
  if b then upperMap i else lowerMap i

/-- Evaluating the face linear map gives precisely the declared restriction. -/
theorem faceMap_apply (i : Fin 4) (b : Bool) (f : CubeField ℝ) :
    faceMap i b f = faceRestriction i b f := by cases b <;> rfl

/-- The fixed alternating orientation of the eight-face coboundary. -/
def orientationSign : Fin 4 → ℝ := ![1, -1, 1, -1]

/-- All eight actual faces satisfy their vertex and signed-binomial divisor conditions. -/
def CubeRegular (f : CubeField ℝ) : Prop :=
  ∀ i b, FaceRegular (faceRestriction i b f)

/-- Each of the 96 face terms has its two explicit local safe-segment anchors. -/
def CubeAnchorChart (α β : Fin 4 → Bool → Fin 6 → Fin 2 → ℝ) (f : CubeField ℝ) : Prop :=
  ∀ i b, AnchorChart (α i b) (β i b) (faceRestriction i b f)

/-- Actual opposite-face densities have four shared coefficient arrays and explicit local branches. -/
noncomputable def cubeAction
    (C : Fin 4 → Fin 6 → Fin 2 → ℝ) (H : Fin 4 → Fin 6 → ℝ)
    (L : Fin 4 → Fin 3 → ℝ) (κ : Fin 4 → ℝ)
    (α β : Fin 4 → Bool → Fin 6 → Fin 2 → ℝ) (f : CubeField ℝ) : ℝ :=
  ∑ i, orientationSign i *
    (faceDensity (C i) (H i) (L i) (κ i) (α i true) (β i true) (faceRestriction i true f) -
      faceDensity (C i) (H i) (L i) (κ i) (α i false) (β i false) (faceRestriction i false f))

/-- The actual logarithmic corner of the eight-face action in any fixed vertex direction. -/
noncomputable def cubeCorner
    (C : Fin 4 → Fin 6 → Fin 2 → ℝ) (H : Fin 4 → Fin 6 → ℝ)
    (L : Fin 4 → Fin 3 → ℝ) (f v : CubeField ℝ) : ℝ :=
  ∑ i, orientationSign i *
    (faceCorner (C i) (H i) (L i) (faceRestriction i true f) (faceRestriction i true v) -
      faceCorner (C i) (H i) (L i) (faceRestriction i false f) (faceRestriction i false v))

/-- The exact rational tangent of a cube corner, linear in the pilot's 48+24 coefficients. -/
noncomputable def cubeCornerTangent
    (C : Fin 4 → Fin 6 → Fin 2 → ℝ) (H : Fin 4 → Fin 6 → ℝ)
    (f η v : CubeField ℝ) : ℝ :=
  ∑ i, orientationSign i *
    (faceCornerTangent (C i) (H i) (faceRestriction i true f)
        (faceRestriction i true η) (faceRestriction i true v) -
      faceCornerTangent (C i) (H i) (faceRestriction i false f)
        (faceRestriction i false η) (faceRestriction i false v))

/-- Restriction preserves the normalized logarithmic variation exactly. -/
theorem faceRestriction_div (i : Fin 4) (b : Bool) (f η : CubeField ℝ) :
    faceRestriction i b (fun j ↦ η j / f j) =
      fun k ↦ faceRestriction i b η k / faceRestriction i b f k := by
  funext k
  cases b <;> fin_cases i <;> fin_cases k <;> rfl

/-- Any actual differentiable sixteen-vertex curve restricts to the stated face curve. -/
theorem hasDerivAt_faceRestriction (F : ℝ → CubeField ℝ) (η : CubeField ℝ) (t : ℝ)
    (hF : HasDerivAt F η t) (i : Fin 4) (b : Bool) :
    HasDerivAt (fun r ↦ faceRestriction i b (F r)) (faceRestriction i b η) t := by
  simpa only [← faceMap_apply, LinearMap.coe_toContinuousLinearMap'] using!
    ((faceMap i b).toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t hF


/-- The actual locally anchored eight-face action differentiates to its stated logarithmic corner. -/
theorem hasDerivAt_cubeAction
    (C : Fin 4 → Fin 6 → Fin 2 → ℝ) (H : Fin 4 → Fin 6 → ℝ)
    (L : Fin 4 → Fin 3 → ℝ) (κ : Fin 4 → ℝ)
    (α β : Fin 4 → Bool → Fin 6 → Fin 2 → ℝ)
    (F : ℝ → CubeField ℝ) (η : CubeField ℝ) (t : ℝ)
    (hF : HasDerivAt F η t) (hf : CubeRegular (F t)) (ha : CubeAnchorChart α β (F t)) :
    HasDerivAt (fun r ↦ cubeAction C H L κ α β (F r))
      (cubeCorner C H L (F t) (fun j ↦ η j / F t j)) t := by
  have hd (i : Fin 4) (b : Bool) :=
    hasDerivAt_faceDensity (C i) (H i) (L i) (κ i) (α i b) (β i b)
      (fun r ↦ faceRestriction i b (F r)) (faceRestriction i b η) t
      (hasDerivAt_faceRestriction F η t hF i b) (hf i b) (ha i b)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun (i : Fin 4) _ ↦
    ((hd i true).sub (hd i false)).const_mul (orientationSign i))
  simpa only [cubeAction, cubeCorner, faceRestriction_div] using! hs

/-- The rational eight-face pilot expression is the actual derivative of a fixed log corner. -/
theorem hasDerivAt_cubeCorner
    (C : Fin 4 → Fin 6 → Fin 2 → ℝ) (H : Fin 4 → Fin 6 → ℝ)
    (L : Fin 4 → Fin 3 → ℝ)
    (F : ℝ → CubeField ℝ) (η v : CubeField ℝ) (t : ℝ)
    (hF : HasDerivAt F η t) (hf : CubeRegular (F t)) :
    HasDerivAt (fun r ↦ cubeCorner C H L (F r) v)
      (cubeCornerTangent C H (F t) η v) t := by
  have hd (i : Fin 4) (b : Bool) :=
    hasDerivAt_faceCorner (C i) (H i) (L i)
      (fun r ↦ faceRestriction i b (F r)) (faceRestriction i b η) (faceRestriction i b v) t
      (hasDerivAt_faceRestriction F η t hF i b) (hf i b)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun (i : Fin 4) _ ↦
    ((hd i true).sub (hd i false)).const_mul (orientationSign i))
  simpa only [cubeCorner, cubeCornerTangent] using! hs

/-- In particular, the corner is the actual unrestricted directional derivative at the given field. -/
theorem hasDerivAt_cubeAction_directional
    (C : Fin 4 → Fin 6 → Fin 2 → ℝ) (H : Fin 4 → Fin 6 → ℝ)
    (L : Fin 4 → Fin 3 → ℝ) (κ : Fin 4 → ℝ)
    (α β : Fin 4 → Bool → Fin 6 → Fin 2 → ℝ)
    (f η : CubeField ℝ) (hf : CubeRegular f) (ha : CubeAnchorChart α β f) :
    HasDerivAt (fun t : ℝ ↦ cubeAction C H L κ α β (f + t • η))
      (cubeCorner C H L f (fun j ↦ η j / f j)) 0 := by
  have hd : HasDerivAt (fun t : ℝ ↦ f + t • η) η 0 := by
    simpa only [one_smul, zero_add] using!
      (hasDerivAt_const (0 : ℝ) f).add ((hasDerivAt_id (0 : ℝ)).smul_const η)
  simpa only [zero_smul, add_zero] using!
    hasDerivAt_cubeAction C H L κ α β (fun t : ℝ ↦ f + t • η) η 0 hd
      (by simpa only [zero_smul, add_zero] using hf)
      (by simpa only [zero_smul, add_zero] using ha)

end IntegrableSystems.Variational.Multiform.DilogCubeVariation

