module

public import IntegrableSystems.Variational.Multiform.LocalDilogPrimitive
public import IntegrableSystems.Variational.Multiform.LogRatioObstruction

/-!
# Actual opposite-product dilogarithm variations

The logarithmic binomial corner weights and their rational tangent derivatives
come from actual anchored primitives. Branch anchors are explicit; no global
closure statement is inferred from these local derivatives.
-/

@[expose] public section

namespace IntegrableSystems.Variational.Multiform.DilogOppositePairVariation

open OppositePairThreeForm LogRatioObstruction LocalDilogPrimitive
open scoped BigOperators

/-- Opposite cube vertices in the established weight order. -/
def oppositePair : Fin 4 → Fin 8 × Fin 8 := ![(0, 7), (1, 6), (2, 5), (3, 4)]

/-- The six unordered opposite-product pairs, in the pilot's exact order. -/
def productPair : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- Positive and negative signed ratios, in that order. -/
def pairSign : Fin 2 → ℝ := ![1, -1]

/-- The six quadratic monomials in three opposite-pair log ratios. -/
def quadraticPair : Fin 6 → Fin 3 × Fin 3 := ![(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]

/-- One opposite product on an actual eight-vertex face. -/
def oppositeProduct (q : Fin 8 → ℝ) (i : Fin 4) : ℝ :=
  q (oppositePair i).1 * q (oppositePair i).2

/-- Its logarithmic variation in an unrestricted vertex direction. -/
noncomputable def productLogVariation (q η : Fin 8 → ℝ) (i : Fin 4) : ℝ :=
  η (oppositePair i).1 / q (oppositePair i).1 +
    η (oppositePair i).2 / q (oppositePair i).2

/-- The exact logarithmic binomial weight obtained from the actual primitive. -/
noncomputable def pairWeight (p q σ : ℝ) : ℝ :=
  Real.log |p| + Real.log |q| - 2 * Real.log |q - σ * p|

/-- Its rational first variation, with ordinary product derivatives as inputs. -/
noncomputable def pairWeightVariation (p q σ dp dq : ℝ) : ℝ :=
  dp / p + dq / q - 2 * ((dq - σ * dp) / (q - σ * p))

/-- The pilot's rational row is the actual derivative of the logarithmic corner weight. -/
theorem hasDerivAt_pairWeight (P Q : ℝ → ℝ) (t σ dp dq : ℝ)
    (hP : HasDerivAt P dp t) (hQ : HasDerivAt Q dq t)
    (hp : P t ≠ 0) (hq : Q t ≠ 0) (hbin : Q t - σ * P t ≠ 0) :
    HasDerivAt (fun s ↦ pairWeight (P s) (Q s) σ)
      (pairWeightVariation (P t) (Q t) σ dp dq) t := by
  have hb := (hQ.sub (hP.const_mul σ)).log hbin
  simpa only [pairWeight, pairWeightVariation, Real.log_abs] using!
    ((hP.log hp).add (hQ.log hq)).sub (hb.const_mul 2)

/-- The signed product ratio has the actual logarithmic first variation on its nonzero chart. -/
theorem hasDerivAt_signedRatio (P Q : ℝ → ℝ) (t σ dp dq : ℝ)
    (hP : HasDerivAt P dp t) (hQ : HasDerivAt Q dq t)
    (hp : P t ≠ 0) (hq : Q t ≠ 0) :
    HasDerivAt (fun s ↦ σ * P s / Q s)
      ((σ * P t / Q t) * (dp / P t - dq / Q t)) t := by
  have he : ((σ * dp) * Q t - (σ * P t) * dq) / (Q t) ^ 2 =
      (σ * P t / Q t) * (dp / P t - dq / Q t) := by
    field_simp
  simpa only [he] using! (hP.const_mul σ).div hQ hq


/-- Full vertex support gives each actual opposite-product pivot. -/
theorem oppositeProduct_ne_zero (q : Fin 8 → ℝ) (hq : ∀ i, q i ≠ 0) (j : Fin 4) :
    oppositeProduct q j ≠ 0 :=
  mul_ne_zero (hq (oppositePair j).1) (hq (oppositePair j).2)

/-- An actual opposite product differentiates to itself times its stated log variation. -/
theorem hasDerivAt_oppositeProduct (Q : ℝ → Fin 8 → ℝ) (η : Fin 8 → ℝ) (t : ℝ)
    (hQ : HasDerivAt Q η t) (hq : ∀ i, Q t i ≠ 0) (j : Fin 4) :
    HasDerivAt (fun s ↦ oppositeProduct (Q s) j)
      (oppositeProduct (Q t) j * productLogVariation (Q t) η j) t := by
  have h := (hasDerivAt_pi.mp hQ (oppositePair j).1).mul
    (hasDerivAt_pi.mp hQ (oppositePair j).2)
  have he : η (oppositePair j).1 * Q t (oppositePair j).2 +
      Q t (oppositePair j).1 * η (oppositePair j).2 =
      oppositeProduct (Q t) j * productLogVariation (Q t) η j := by
    dsimp [oppositeProduct, productLogVariation]
    field_simp [hq (oppositePair j).1, hq (oppositePair j).2]
  simpa only [oppositeProduct, he] using! h

/-- A signed ratio of the actual opposite products. -/
noncomputable def pairRatio (q : Fin 8 → ℝ) (j : Fin 6) (s : Fin 2) : ℝ :=
  pairSign s * oppositeProduct q (productPair j).1 / oppositeProduct q (productPair j).2

/-- The logarithmic direction coefficient of an opposite product. -/
def productDirection (v : Fin 8 → ℝ) (i : Fin 4) : ℝ :=
  v (oppositePair i).1 + v (oppositePair i).2

/-- The ratio exponent coefficient in a fixed logarithmic vertex direction. -/
def pairDirection (v : Fin 8 → ℝ) (j : Fin 6) : ℝ :=
  productDirection v (productPair j).1 - productDirection v (productPair j).2

/-- The actual opposite-product ratio has the claimed logarithmic directional derivative. -/
theorem hasDerivAt_pairRatio (Q : ℝ → Fin 8 → ℝ) (η : Fin 8 → ℝ) (t : ℝ)
    (hQ : HasDerivAt Q η t) (hq : ∀ i, Q t i ≠ 0) (j : Fin 6) (s : Fin 2) :
    HasDerivAt (fun r ↦ pairRatio (Q r) j s)
      (pairRatio (Q t) j s *
        (productLogVariation (Q t) η (productPair j).1 -
          productLogVariation (Q t) η (productPair j).2)) t := by
  have hp := oppositeProduct_ne_zero (Q t) hq (productPair j).1
  have hb := oppositeProduct_ne_zero (Q t) hq (productPair j).2
  simpa only [pairRatio, mul_div_cancel_left₀ _ hp, mul_div_cancel_left₀ _ hb] using!
    hasDerivAt_signedRatio
      (fun r ↦ oppositeProduct (Q r) (productPair j).1)
      (fun r ↦ oppositeProduct (Q r) (productPair j).2)
      t (pairSign s)
      (oppositeProduct (Q t) (productPair j).1 * productLogVariation (Q t) η (productPair j).1)
      (oppositeProduct (Q t) (productPair j).2 * productLogVariation (Q t) η (productPair j).2)
      (hasDerivAt_oppositeProduct Q η t hQ hq _) (hasDerivAt_oppositeProduct Q η t hQ hq _) hp hb


/-- One actual anchored opposite-product dilogarithmic density term. -/
noncomputable def pairDensity (α β : ℝ) (q : Fin 8 → ℝ) (j : Fin 6) (s : Fin 2) : ℝ :=
  antisymmetricPrimitive α β (pairRatio q j s)

/-- Its local corner in a fixed logarithmic vertex direction. -/
noncomputable def pairCorner (q v : Fin 8 → ℝ) (j : Fin 6) (s : Fin 2) : ℝ :=
  pairDirection v j *
    pairWeight (oppositeProduct q (productPair j).1) (oppositeProduct q (productPair j).2) (pairSign s)

/-- The exact rational tangent weight of this corner along a varying background. -/
noncomputable def pairCornerTangent (q η v : Fin 8 → ℝ) (j : Fin 6) (s : Fin 2) : ℝ :=
  let a := (productPair j).1
  let b := (productPair j).2
  let Pa := oppositeProduct q a
  let Pb := oppositeProduct q b
  let Ta := productLogVariation q η a
  let Tb := productLogVariation q η b
  pairDirection v j * (Ta + Tb - 2 * ((Pb * Tb - pairSign s * (Pa * Ta)) / (Pb - pairSign s * Pa)))

/-- The displayed corner is the actual derivative of the anchored face density. -/
theorem hasDerivAt_pairDensity (Q : ℝ → Fin 8 → ℝ) (η : Fin 8 → ℝ) (t α β : ℝ)
    (hQ : HasDerivAt Q η t) (hq : ∀ i, Q t i ≠ 0) (j : Fin 6) (s : Fin 2)
    (hbin : oppositeProduct (Q t) (productPair j).2 -
      pairSign s * oppositeProduct (Q t) (productPair j).1 ≠ 0)
    (hα : SafeSegment α (pairRatio (Q t) j s))
    (hβ : SafeSegment β (pairRatio (Q t) j s)⁻¹) :
    HasDerivAt (fun r ↦ pairDensity α β (Q r) j s)
      (pairCorner (Q t) (fun i ↦ η i / Q t i) j s) t := by
  have hs : pairSign s = 1 ∨ pairSign s = -1 := by fin_cases s <;> simp [pairSign]
  have hw : Real.log |pairRatio (Q t) j s| - 2 * Real.log |1 - pairRatio (Q t) j s| =
      pairWeight (oppositeProduct (Q t) (productPair j).1)
        (oppositeProduct (Q t) (productPair j).2) (pairSign s) :=
    signed_pair_weight _ _ _ (oppositeProduct_ne_zero _ hq _)
      (oppositeProduct_ne_zero _ hq _) hbin hs
  have hd := hasDerivAt_antisymmetricPrimitive_comp α β t
    (productLogVariation (Q t) η (productPair j).1 - productLogVariation (Q t) η (productPair j).2)
    (fun r ↦ pairRatio (Q r) j s) (hasDerivAt_pairRatio Q η t hQ hq j s) hα hβ
  simpa only [pairDensity, hw, pairCorner, pairDirection, productDirection,
    productLogVariation, mul_comm] using! hd

/-- The pilot's corner tangent is a genuine derivative under any differentiable input curve. -/
theorem hasDerivAt_pairCorner (Q : ℝ → Fin 8 → ℝ) (η v : Fin 8 → ℝ) (t : ℝ)
    (hQ : HasDerivAt Q η t) (hq : ∀ i, Q t i ≠ 0) (j : Fin 6) (s : Fin 2)
    (hbin : oppositeProduct (Q t) (productPair j).2 -
      pairSign s * oppositeProduct (Q t) (productPair j).1 ≠ 0) :
    HasDerivAt (fun r ↦ pairCorner (Q r) v j s) (pairCornerTangent (Q t) η v j s) t := by
  have hp := oppositeProduct_ne_zero (Q t) hq (productPair j).1
  have hb := oppositeProduct_ne_zero (Q t) hq (productPair j).2
  have hd := hasDerivAt_pairWeight
    (fun r ↦ oppositeProduct (Q r) (productPair j).1)
    (fun r ↦ oppositeProduct (Q r) (productPair j).2)
    t (pairSign s)
    (oppositeProduct (Q t) (productPair j).1 * productLogVariation (Q t) η (productPair j).1)
    (oppositeProduct (Q t) (productPair j).2 * productLogVariation (Q t) η (productPair j).2)
    (hasDerivAt_oppositeProduct Q η t hQ hq _) (hasDerivAt_oppositeProduct Q η t hQ hq _) hp hb hbin
  simpa only [pairCorner, pairCornerTangent, pairWeightVariation,
    mul_div_cancel_left₀ _ hp, mul_div_cancel_left₀ _ hb] using! hd.const_mul (pairDirection v j)


/-- Three actual opposite-product log ratios, based at product zero. -/
noncomputable def ratioLog (q : Fin 8 → ℝ) (i : Fin 3) : ℝ :=
  Real.log |oppositeProduct q i.succ / oppositeProduct q 0|

/-- Their logarithmic directional coefficients. -/
def ratioDirection (v : Fin 8 → ℝ) (i : Fin 3) : ℝ :=
  productDirection v i.succ - productDirection v 0

/-- Their actual tangents along an ordinary vertex curve. -/
noncomputable def ratioTangent (q η : Fin 8 → ℝ) (i : Fin 3) : ℝ :=
  productLogVariation q η i.succ - productLogVariation q η 0

/-- Ordinary ratio tangents equal the coefficients of the normalized logarithmic direction. -/
theorem ratioTangent_eq_direction (q η : Fin 8 → ℝ) (i : Fin 3) :
    ratioTangent q η i = ratioDirection (fun v ↦ η v / q v) i := rfl

/-- Every log-ratio term differentiates along the actual nonzero vertex curve. -/
theorem hasDerivAt_ratioLog (Q : ℝ → Fin 8 → ℝ) (η : Fin 8 → ℝ) (t : ℝ)
    (hQ : HasDerivAt Q η t) (hq : ∀ i, Q t i ≠ 0) (i : Fin 3) :
    HasDerivAt (fun r ↦ ratioLog (Q r) i) (ratioTangent (Q t) η i) t := by
  have hp := oppositeProduct_ne_zero (Q t) hq i.succ
  have h0 := oppositeProduct_ne_zero (Q t) hq 0
  have hr : HasDerivAt (fun r ↦ oppositeProduct (Q r) i.succ / oppositeProduct (Q r) 0)
      ((oppositeProduct (Q t) i.succ / oppositeProduct (Q t) 0) *
        (productLogVariation (Q t) η i.succ - productLogVariation (Q t) η 0)) t := by
    simpa only [one_mul, mul_div_cancel_left₀ _ hp, mul_div_cancel_left₀ _ h0] using!
      hasDerivAt_signedRatio
        (fun r ↦ oppositeProduct (Q r) i.succ) (fun r ↦ oppositeProduct (Q r) 0) t 1
        (oppositeProduct (Q t) i.succ * productLogVariation (Q t) η i.succ)
        (oppositeProduct (Q t) 0 * productLogVariation (Q t) η 0)
        (hasDerivAt_oppositeProduct Q η t hQ hq _) (hasDerivAt_oppositeProduct Q η t hQ hq _) hp h0
  have hn := div_ne_zero hp h0
  simpa only [ratioLog, ratioTangent, Real.log_abs, mul_div_cancel_left₀ _ hn] using! hr.log hn

/-- One of the six actual quadratic log-ratio density monomials. -/
noncomputable def quadraticDensity (q : Fin 8 → ℝ) (j : Fin 6) : ℝ :=
  ratioLog q (quadraticPair j).1 * ratioLog q (quadraticPair j).2

/-- Its corner in a fixed logarithmic vertex direction. -/
noncomputable def quadraticCorner (q v : Fin 8 → ℝ) (j : Fin 6) : ℝ :=
  ratioDirection v (quadraticPair j).1 * ratioLog q (quadraticPair j).2 +
    ratioDirection v (quadraticPair j).2 * ratioLog q (quadraticPair j).1

/-- Its rational background tangent, including the factor two on diagonal terms. -/
noncomputable def quadraticCornerTangent (q η v : Fin 8 → ℝ) (j : Fin 6) : ℝ :=
  ratioDirection v (quadraticPair j).1 * ratioTangent q η (quadraticPair j).2 +
    ratioDirection v (quadraticPair j).2 * ratioTangent q η (quadraticPair j).1

/-- The quadratic log-ratio corner is the actual derivative of its density monomial. -/
theorem hasDerivAt_quadraticDensity (Q : ℝ → Fin 8 → ℝ) (η : Fin 8 → ℝ) (t : ℝ)
    (hQ : HasDerivAt Q η t) (hq : ∀ i, Q t i ≠ 0) (j : Fin 6) :
    HasDerivAt (fun r ↦ quadraticDensity (Q r) j)
      (quadraticCorner (Q t) (fun i ↦ η i / Q t i) j) t := by
  simpa only [quadraticDensity, quadraticCorner, ← ratioTangent_eq_direction, mul_comm] using!
    (hasDerivAt_ratioLog Q η t hQ hq (quadraticPair j).1).mul
      (hasDerivAt_ratioLog Q η t hQ hq (quadraticPair j).2)

/-- The pilot's quadratic columns are genuine derivatives of the corresponding corners. -/
theorem hasDerivAt_quadraticCorner (Q : ℝ → Fin 8 → ℝ) (η v : Fin 8 → ℝ) (t : ℝ)
    (hQ : HasDerivAt Q η t) (hq : ∀ i, Q t i ≠ 0) (j : Fin 6) :
    HasDerivAt (fun r ↦ quadraticCorner (Q r) v j)
      (quadraticCornerTangent (Q t) η v j) t := by
  simpa only [quadraticCorner, quadraticCornerTangent] using!
    ((hasDerivAt_ratioLog Q η t hQ hq (quadraticPair j).2).const_mul
      (ratioDirection v (quadraticPair j).1)).add
    ((hasDerivAt_ratioLog Q η t hQ hq (quadraticPair j).1).const_mul
      (ratioDirection v (quadraticPair j).2))


/-- All vertex pivots and all twelve signed binomial divisors on one face. -/
def FaceRegular (q : Fin 8 → ℝ) : Prop :=
  (∀ i, q i ≠ 0) ∧ ∀ j s,
    oppositeProduct q (productPair j).2 - pairSign s * oppositeProduct q (productPair j).1 ≠ 0

/-- Explicit local primitive branches for the twelve signed face ratios. -/
def AnchorChart (α β : Fin 6 → Fin 2 → ℝ) (q : Fin 8 → ℝ) : Prop :=
  ∀ j s, SafeSegment (α j s) (pairRatio q j s) ∧ SafeSegment (β j s) (pairRatio q j s)⁻¹

/-- The exact twelve-dilogarithm, six-quadratic, three-linear, constant face ansatz. -/
noncomputable def faceDensity (C : Fin 6 → Fin 2 → ℝ) (H : Fin 6 → ℝ) (L : Fin 3 → ℝ)
    (κ : ℝ) (α β : Fin 6 → Fin 2 → ℝ) (q : Fin 8 → ℝ) : ℝ :=
  (∑ j, ∑ s, C j s * pairDensity (α j s) (β j s) q j s) +
    (∑ j, H j * quadraticDensity q j) + (∑ i, L i * ratioLog q i) + κ

/-- The actual logarithmic corner of the finite face ansatz. -/
noncomputable def faceCorner (C : Fin 6 → Fin 2 → ℝ) (H : Fin 6 → ℝ) (L : Fin 3 → ℝ)
    (q v : Fin 8 → ℝ) : ℝ :=
  (∑ j, ∑ s, C j s * pairCorner q v j s) +
    (∑ j, H j * quadraticCorner q v j) + (∑ i, L i * ratioDirection v i)

/-- Its rational background tangent; the linear and constant density terms disappear here. -/
noncomputable def faceCornerTangent (C : Fin 6 → Fin 2 → ℝ) (H : Fin 6 → ℝ)
    (q η v : Fin 8 → ℝ) : ℝ :=
  (∑ j, ∑ s, C j s * pairCornerTangent q η v j s) +
    (∑ j, H j * quadraticCornerTangent q η v j)

/-- The finite face corner is obtained by differentiating the actual locally anchored density. -/
theorem hasDerivAt_faceDensity (C : Fin 6 → Fin 2 → ℝ) (H : Fin 6 → ℝ) (L : Fin 3 → ℝ)
    (κ : ℝ) (α β : Fin 6 → Fin 2 → ℝ)
    (Q : ℝ → Fin 8 → ℝ) (η : Fin 8 → ℝ) (t : ℝ)
    (hQ : HasDerivAt Q η t) (hq : FaceRegular (Q t)) (ha : AnchorChart α β (Q t)) :
    HasDerivAt (fun r ↦ faceDensity C H L κ α β (Q r))
      (faceCorner C H L (Q t) (fun i ↦ η i / Q t i)) t := by
  have hD : HasDerivAt (fun r ↦ ∑ j, ∑ s, C j s * pairDensity (α j s) (β j s) (Q r) j s)
      (∑ j, ∑ s, C j s * pairCorner (Q t) (fun i ↦ η i / Q t i) j s) t := by
    apply HasDerivAt.fun_sum
    intro j _
    apply HasDerivAt.fun_sum
    intro s _
    exact (hasDerivAt_pairDensity Q η t (α j s) (β j s) hQ hq.1 j s
      (hq.2 j s) (ha j s).1 (ha j s).2).const_mul (C j s)
  have hH : HasDerivAt (fun r ↦ ∑ j, H j * quadraticDensity (Q r) j)
      (∑ j, H j * quadraticCorner (Q t) (fun i ↦ η i / Q t i) j) t := by
    apply HasDerivAt.fun_sum
    intro j _
    exact (hasDerivAt_quadraticDensity Q η t hQ hq.1 j).const_mul (H j)
  have hL : HasDerivAt (fun r ↦ ∑ i, L i * ratioLog (Q r) i)
      (∑ i, L i * ratioDirection (fun v ↦ η v / Q t v) i) t := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa only [ratioTangent_eq_direction] using! (hasDerivAt_ratioLog Q η t hQ hq.1 i).const_mul (L i)
  simpa only [faceDensity, faceCorner, add_zero] using! ((hD.add hH).add hL).add (hasDerivAt_const t κ)

/-- Every rational pilot row is an actual derivative of the finite face corner along its input curve. -/
theorem hasDerivAt_faceCorner (C : Fin 6 → Fin 2 → ℝ) (H : Fin 6 → ℝ) (L : Fin 3 → ℝ)
    (Q : ℝ → Fin 8 → ℝ) (η v : Fin 8 → ℝ) (t : ℝ)
    (hQ : HasDerivAt Q η t) (hq : FaceRegular (Q t)) :
    HasDerivAt (fun r ↦ faceCorner C H L (Q r) v)
      (faceCornerTangent C H (Q t) η v) t := by
  have hD : HasDerivAt (fun r ↦ ∑ j, ∑ s, C j s * pairCorner (Q r) v j s)
      (∑ j, ∑ s, C j s * pairCornerTangent (Q t) η v j s) t := by
    apply HasDerivAt.fun_sum
    intro j _
    apply HasDerivAt.fun_sum
    intro s _
    exact (hasDerivAt_pairCorner Q η v t hQ hq.1 j s (hq.2 j s)).const_mul (C j s)
  have hH : HasDerivAt (fun r ↦ ∑ j, H j * quadraticCorner (Q r) v j)
      (∑ j, H j * quadraticCornerTangent (Q t) η v j) t := by
    apply HasDerivAt.fun_sum
    intro j _
    exact (hasDerivAt_quadraticCorner Q η v t hQ hq.1 j).const_mul (H j)
  simpa only [faceCorner, faceCornerTangent, add_zero] using!
    (hD.add hH).add (hasDerivAt_const t (∑ i, L i * ratioDirection v i))

end IntegrableSystems.Variational.Multiform.DilogOppositePairVariation

