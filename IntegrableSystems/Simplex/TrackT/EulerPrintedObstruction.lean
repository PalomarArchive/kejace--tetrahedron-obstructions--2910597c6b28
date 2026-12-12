module

public import IntegrableSystems.Simplex.GroupTetrahedronMaps
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Track T5b: a necessary correction to the printed Euler potential

Sergeev arXiv:2303.17726, §2, (2.2)–(2.3), prints denominator `τ₁₂ τ₁₃` in the
shifted squared-cosine formula for θ. The Euler matrix relation's first diagonal entry
forces `τ₁₃ = τ₂₃` on the stated nonzero chart when that printed formula is used.
The shifted-face denominator `τ₁₂ τ₂₃` removes this particular obstruction.
This checks a necessary condition only; it does not prove the corrected potential bridge.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.EulerPrintedObstruction

open GroupTetrahedronMaps

variable {K : Type*}

/-- Algebraic rotation block, with cosine/sine supplied as separate coordinates. -/
def rotation [CommRing K] (c s : K) : Matrix (Fin 2) (Fin 2) K := !![c, -s; s, c]

/-- The first diagonal entry of the Euler matrix relation. No trigonometric branch is assumed. -/
theorem diagonal [CommRing K] (a b c d e f a' b' c' d' e' f' : K)
    (h : emb12 (rotation a b) * emb13 (rotation c d) * emb23 (rotation e f) =
      emb23 (rotation e' f') * emb13 (rotation c' d') * emb12 (rotation a' b')) :
    a * c = c' * a' := by
  have he := congrArg (fun m : Matrix (Fin 3) (Fin 3) K ↦ m 0 0) h
  simpa [rotation, emb12, emb13, emb23] using he

section Field

variable [Field K]

/-- The product of the two printed input squared-cosine ratios. -/
theorem printed_product (e₂ e₃ x x₁ x₂ x₁₂ x₁₃ top : K)
    (h₁ : x₁ ≠ 0) (h₂ : x₂ ≠ 0) (h₁₂ : x₁₂ ≠ 0) (h₁₃ : x₁₃ ≠ 0) :
    (e₃ * x * x₁₂ / (x₁ * x₂)) * (e₂ * x₂ * top / (x₁₂ * x₁₃)) =
      e₂ * e₃ * x * top / (x₁ * x₁₃) := by
  field_simp

/-- The product of the two printed output squared-cosine ratios. -/
theorem output_product (e₂ e₃ x x₁ x₃ x₁₃ x₂₃ top : K)
    (h₁ : x₁ ≠ 0) (h₃ : x₃ ≠ 0) (h₁₃ : x₁₃ ≠ 0) (h₂₃ : x₂₃ ≠ 0) :
    (e₂ * x * x₁₃ / (x₁ * x₃)) * (e₃ * x₃ * top / (x₁₃ * x₂₃)) =
      e₂ * e₃ * x * top / (x₁ * x₂₃) := by
  field_simp

/-- The printed substitution satisfies the necessary squared diagonal identity exactly on the
extra face-equality locus, under explicit nonzero hypotheses. Here `eᵢ` denotes `ηᵢ²`. -/
theorem printed_diagonal_iff (e₂ e₃ x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃ top : K)
    (he₂ : e₂ ≠ 0) (he₃ : e₃ ≠ 0) (hx : x ≠ 0) (ht : top ≠ 0)
    (h₁ : x₁ ≠ 0) (h₂ : x₂ ≠ 0) (h₃ : x₃ ≠ 0)
    (h₁₂ : x₁₂ ≠ 0) (h₁₃ : x₁₃ ≠ 0) (h₂₃ : x₂₃ ≠ 0) :
    (e₃ * x * x₁₂ / (x₁ * x₂)) * (e₂ * x₂ * top / (x₁₂ * x₁₃)) =
      (e₂ * x * x₁₃ / (x₁ * x₃)) * (e₃ * x₃ * top / (x₁₃ * x₂₃)) ↔
      x₁₃ = x₂₃ := by
  rw [printed_product _ _ _ _ _ _ _ _ h₁ h₂ h₁₂ h₁₃,
    output_product _ _ _ _ _ _ _ _ h₁ h₃ h₁₃ h₂₃]
  rw [div_eq_div_iff (mul_ne_zero h₁ h₁₃) (mul_ne_zero h₁ h₂₃),
    mul_right_inj' (mul_ne_zero (mul_ne_zero (mul_ne_zero he₂ he₃) hx) ht),
    mul_right_inj' h₁, eq_comm]

/-- Replacing the shifted θ denominator by the shifted face `τ₁₂ τ₂₃` satisfies this
necessary diagonal relation. The other Euler entries and branch conditions remain to be checked. -/
theorem corrected_diagonal (e₂ e₃ x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃ top : K)
    (h₁ : x₁ ≠ 0) (h₂ : x₂ ≠ 0) (h₃ : x₃ ≠ 0)
    (h₁₂ : x₁₂ ≠ 0) (h₁₃ : x₁₃ ≠ 0) (h₂₃ : x₂₃ ≠ 0) :
    (e₃ * x * x₁₂ / (x₁ * x₂)) * (e₂ * x₂ * top / (x₁₂ * x₂₃)) =
      (e₂ * x * x₁₃ / (x₁ * x₃)) * (e₃ * x₃ * top / (x₁₃ * x₂₃)) := by
  field_simp

/-- The four printed ratios and the Euler diagonal relation force equal face values.
This explicitly connects the ratio obstruction to the matrix's necessary entry equation. -/
theorem printed_ratios_force_face_equality (e₂ e₃ x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃ top a c a' c' : K)
    (he₂ : e₂ ≠ 0) (he₃ : e₃ ≠ 0) (hx : x ≠ 0) (ht : top ≠ 0)
    (h₁ : x₁ ≠ 0) (h₂ : x₂ ≠ 0) (h₃ : x₃ ≠ 0)
    (h₁₂ : x₁₂ ≠ 0) (h₁₃ : x₁₃ ≠ 0) (h₂₃ : x₂₃ ≠ 0)
    (hdiag : a * c = c' * a')
    (ha : a ^ 2 = e₃ * x * x₁₂ / (x₁ * x₂))
    (hc : c ^ 2 = e₂ * x₂ * top / (x₁₂ * x₁₃))
    (ha' : a' ^ 2 = e₃ * x₃ * top / (x₁₃ * x₂₃))
    (hc' : c' ^ 2 = e₂ * x * x₁₃ / (x₁ * x₃)) : x₁₃ = x₂₃ := by
  apply (printed_diagonal_iff _ _ _ _ _ _ _ _ _ _
    he₂ he₃ hx ht h₁ h₂ h₃ h₁₂ h₁₃ h₂₃).mp
  rw [← ha, ← hc, ← hc', ← ha', ← mul_pow, ← mul_pow, hdiag]

end Field

end IntegrableSystems.Simplex.TrackT.EulerPrintedObstruction
