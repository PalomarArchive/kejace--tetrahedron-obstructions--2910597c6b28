module

public import IntegrableSystems.Variational.Multiform.DilogOppositePairVariation

/-!
# A single outer-product factor in each opposite-pair dilogarithm Hessian

The statements concern actual logarithmic directions on the explicit face chart.
The scalar factor may vanish. No separate matrix-rank assertion is assumed.
-/

@[expose] public section

namespace IntegrableSystems.Variational.Multiform.DilogHessianFactorization

open DilogOppositePairVariation

/-- The rational weight derivative factors through the difference of logarithmic product velocities. -/
theorem pair_weight_tangent_factor (Pa Pb σ Ta Tb : ℝ) (h : Pb - σ * Pa ≠ 0) :
    Ta + Tb - 2 * ((Pb * Tb - σ * (Pa * Ta)) / (Pb - σ * Pa)) =
      ((Pb + σ * Pa) / (Pb - σ * Pa)) * (Ta - Tb) := by
  field_simp
  ring

/-- The scalar multiplying the product of the two fixed ratio-exponent directions. -/
noncomputable def pairHessianScalar (q : Fin 8 → ℝ) (j : Fin 6) (s : Fin 2) : ℝ :=
  (oppositeProduct q (productPair j).2 + pairSign s * oppositeProduct q (productPair j).1) /
    (oppositeProduct q (productPair j).2 - pairSign s * oppositeProduct q (productPair j).1)

/-- Exact factorization of the already proved actual corner tangent. -/
theorem pairCornerTangent_factor (q η v : Fin 8 → ℝ) (j : Fin 6) (s : Fin 2)
    (h : oppositeProduct q (productPair j).2 -
      pairSign s * oppositeProduct q (productPair j).1 ≠ 0) :
    pairCornerTangent q η v j s =
      pairHessianScalar q j s * pairDirection v j *
        (productLogVariation q η (productPair j).1 -
          productLogVariation q η (productPair j).2) := by
  dsimp [pairCornerTangent]
  rw [pair_weight_tangent_factor _ _ _ _ _ h]
  dsimp [pairHessianScalar]
  ring

/-- Multiplying a log direction by its nonzero background gives the corresponding ordinary velocity. -/
theorem productLogVariation_logDirection (q w : Fin 8 → ℝ)
    (hq : ∀ i, q i ≠ 0) (j : Fin 4) :
    productLogVariation q (fun i ↦ q i * w i) j = productDirection w j := by
  simp only [productLogVariation, productDirection,
    mul_div_cancel_left₀ _ (hq _)]

/-- The actual logarithmic Hessian factors through one scalar ratio-exponent functional in each direction. -/
theorem pair_log_hessian_factor (q w v : Fin 8 → ℝ) (hq : FaceRegular q)
    (j : Fin 6) (s : Fin 2) :
    pairCornerTangent q (fun i ↦ q i * w i) v j s =
      pairHessianScalar q j s * pairDirection v j * pairDirection w j := by
  rw [pairCornerTangent_factor _ _ _ j s (hq.2 j s),
    productLogVariation_logDirection q w hq.1,
    productLogVariation_logDirection q w hq.1]
  rfl

/-- The actual log-direction Hessian is symmetric on the declared face chart. -/
theorem pair_log_hessian_symmetric (q w v : Fin 8 → ℝ) (hq : FaceRegular q)
    (j : Fin 6) (s : Fin 2) :
    pairCornerTangent q (fun i ↦ q i * w i) v j s =
      pairCornerTangent q (fun i ↦ q i * v i) w j s := by
  rw [pair_log_hessian_factor q w v hq, pair_log_hessian_factor q v w hq]
  ring

/-- Any direction preserving this ratio to first logarithmic order lies in the Hessian kernel. -/
theorem pair_log_hessian_zero_of_direction_zero (q w v : Fin 8 → ℝ)
    (hq : FaceRegular q) (j : Fin 6) (s : Fin 2) (hw : pairDirection w j = 0) :
    pairCornerTangent q (fun i ↦ q i * w i) v j s = 0 := by
  rw [pair_log_hessian_factor q w v hq, hw, mul_zero]

end IntegrableSystems.Variational.Multiform.DilogHessianFactorization
