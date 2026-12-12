module

public import IntegrableSystems.Simplex.TrackT.LocalTetrahedronABReduction

/-!
# An exact rational chart for the raw shape-A core correspondence

The nine core equations come from Chirkov–Konstantinou-Rizos, arXiv:2403.17070,
§4.2. The chart below concerns the unsupplemented correspondence. It does not
assert a decomposition of exceptional input fibres or an irreducibility theorem.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.RawACoreParametrization

open LocalTetrahedron3x3.Selected

/-- The nine fixed right-hand sides of the raw core equations. -/
structure Target (K : Type*) where
  a : K
  b : K
  c : K
  d : K
  e : K
  f : K
  g : K
  h : K
  i : K

variable {K : Type*} [Field K]

/-- The source input substitution into the nine right-hand sides. -/
def fromInputs (x y z : Fin 5 → K) : Target K :=
  ⟨x 0 * y 0, x 1 * y 0, y 1,
    x 2 * z 0 + x 0 * y 2 * z 1, x 3 * z 0 + x 1 * y 2 * z 1, y 3 * z 1,
    x 2 * z 2 + x 0 * y 2 * z 3, x 3 * z 2 + x 1 * y 2 * z 3, y 3 * z 3⟩

/-- The minor controlling the middle upper-right entry. -/
def minorL (t : Target K) : K := t.b * t.f - t.c * t.e

/-- The coefficient of that entry after eliminating the four forced products. -/
def pivotJ (t : Target K) : K :=
  t.a * t.h * t.f - t.a * t.i * t.e + t.d * t.b * t.i - t.d * t.c * t.h

/-- The first residual rank-one entry multiplied by the elimination pivot. -/
def pivotE (t : Target K) : K := t.b * pivotJ t - t.a * t.h * minorL t

/-- The exact input chart used for the three-unit parametrization. -/
def Chart (t : Target K) : Prop :=
  t.a ≠ 0 ∧ t.h ≠ 0 ∧ pivotJ t ≠ 0 ∧ pivotE t ≠ 0

/-- The original nine unsupplemented block equations, with arbitrary target entries. -/
def Relation (t : Target K) (u v w : Fin 4 → K) : Prop :=
  u 0 * v 0 = t.a ∧
  u 1 * w 0 + u 0 * v 1 * w 2 = t.b ∧
  u 1 * w 1 + u 0 * v 1 * w 3 = t.c ∧
  u 2 * v 0 = t.d ∧
  u 3 * w 0 + u 2 * v 1 * w 2 = t.e ∧
  u 3 * w 1 + u 2 * v 1 * w 3 = t.f ∧
  v 2 = t.g ∧ v 3 * w 2 = t.h ∧ v 3 * w 3 = t.i

/-- Forgetting the scalar entries identifies this relation with the established raw core. -/
theorem relation_fromInputs (x y z u v w : Fin 5 → K) :
    Relation (fromInputs x y z) (fun i ↦ u i.castSucc)
      (fun i ↦ v i.castSucc) (fun i ↦ w i.castSucc) ↔ CoreA x y z u v w := Iff.rfl

/-- The elimination pivot is the negative of the literal selected-map denominator. -/
theorem pivotJ_fromInputs (x y z : Fin 5 → K) :
    pivotJ (fromInputs x y z) = -abDenom x y z := by
  simp only [pivotJ, fromInputs, abDenom]
  ring

/-- The second source invariant is the product of all three block determinants. -/
theorem determinant_fromInputs (x y z : Fin 5 → K) :
    (fromInputs x y z).g * minorL (fromInputs x y z) - pivotJ (fromInputs x y z) =
      abDet x * abDet y * abDet z := by
  simp only [fromInputs, minorL, pivotJ, abDet]
  ring

/-- Polynomial elimination of the middle entry, without any chart hypothesis. -/
theorem relation_balance (t : Target K) (u v w : Fin 4 → K) (hr : Relation t u v w) :
    pivotJ t * v 1 = minorL t * v 0 * v 3 := by
  rcases hr with ⟨ha, hb, hc, hd, he, hf, hg, hh, hi⟩
  simp only [pivotJ, minorL, ← ha, ← hb, ← hc, ← hd, ← he, ← hf, ← hh, ← hi]
  ring

/-- Three residual entries factor polynomially on every raw solution. -/
theorem relation_residuals (t : Target K) (u v w : Fin 4 → K) (hr : Relation t u v w) :
    pivotE t = pivotJ t * u 1 * w 0 ∧
    t.c * pivotJ t - t.a * t.i * minorL t = pivotJ t * u 1 * w 1 ∧
    t.e * pivotJ t - t.d * t.h * minorL t = pivotJ t * u 3 * w 0 := by
  rcases hr with ⟨ha, hb, hc, hd, he, hf, hg, hh, hi⟩
  simp only [pivotE, pivotJ, minorL, ← ha, ← hb, ← hc, ← hd, ← he, ← hf, ← hh, ← hi]
  ring_nf
  simp

/-- First block of the three-unit chart, with parameters `v₁ = p` and `w₁ = r`. -/
def paramU (t : Target K) (p r : K) : Fin 4 → K :=
  ![t.a / p, pivotE t / (pivotJ t * r), t.d / p,
    (t.e * pivotJ t - t.d * t.h * minorL t) / (pivotJ t * r)]

/-- Middle block, with parameters `v₁ = p` and `v₄ = q`. -/
def paramV (t : Target K) (p q : K) : Fin 4 → K :=
  ![p, p * q * minorL t / pivotJ t, t.g, q]

/-- Third block, with parameters `v₄ = q` and `w₁ = r`. -/
def paramW (t : Target K) (q r : K) : Fin 4 → K :=
  ![r, (t.c * pivotJ t - t.a * t.i * minorL t) * r / pivotE t, t.h / q, t.i / q]

/-- The input chart forces all three parameters to be units in every raw solution. -/
theorem relation_parameters_ne_zero (t : Target K) (u v w : Fin 4 → K)
    (hc : Chart t) (hr : Relation t u v w) : v 0 ≠ 0 ∧ v 3 ≠ 0 ∧ w 0 ≠ 0 :=
  ⟨(mul_ne_zero_iff.mp (hr.1.trans_ne hc.1)).2,
    (mul_ne_zero_iff.mp (hr.2.2.2.2.2.2.2.1.trans_ne hc.2.1)).1,
    (mul_ne_zero_iff.mp ((relation_residuals t u v w hr).1.symm.trans_ne hc.2.2.2)).2⟩

/-- The proposed chart formulas satisfy all nine raw equations. -/
theorem relation_param (t : Target K) (p q r : K)
    (hJ : pivotJ t ≠ 0) (hE : pivotE t ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    Relation t (paramU t p r) (paramV t p q) (paramW t q r) := by
  simp [Relation, paramU, paramV, paramW]
  field_simp [hJ, hE, hp, hq, hr]
  simp only [pivotE, pivotJ, minorL]
  ring_nf
  simp

/-- Every raw solution on the chart is recovered from its three forced unit coordinates. -/
theorem relation_reconstruct (t : Target K) (u v w : Fin 4 → K)
    (hc : Chart t) (hr : Relation t u v w) :
    u = paramU t (v 0) (w 0) ∧ v = paramV t (v 0) (v 3) ∧
      w = paramW t (v 3) (w 0) :=
  let hs := relation_residuals t u v w hr
  let hb := relation_balance t u v w hr
  let hz := relation_parameters_ne_zero t u v w hc hr
  by
  have hw : w 1 * pivotE t = (t.c * pivotJ t - t.a * t.i * minorL t) * w 0 :=
    (congrArg (fun a ↦ w 1 * a) hs.1).trans
      (by simpa only [mul_comm, mul_left_comm, mul_assoc] using
        (congrArg (fun a ↦ a * w 0) hs.2.1).symm)
  rcases hr with ⟨ha, hb₀, hc₀, hd, he, hf, hg, hh, hi⟩
  simp only [paramU, paramV, paramW, funext_iff, Fin.forall_fin_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
    eq_div_iff hz.1, eq_div_iff hz.2.1, eq_div_iff hc.2.2.1, eq_div_iff hc.2.2.2,
    eq_div_iff (mul_ne_zero hc.2.2.1 hz.2.2)]
  simp [mul_comm, mul_left_comm, mul_assoc] at ha hd hg hh hi hb hw hs ⊢
  exact ⟨⟨ha, (mul_left_comm _ _ _).trans hs.1.symm,
    (mul_comm _ _).trans hd, hs.2.2.symm⟩, ⟨hb, hg⟩, hw, hh, hi⟩

/-- Exactly the nonzero three-parameter family exhausts the raw relation on this chart. -/
theorem relation_iff_exists_parameters (t : Target K) (u v w : Fin 4 → K) (hc : Chart t) :
    Relation t u v w ↔ ∃ p q r : K, p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧
      u = paramU t p r ∧ v = paramV t p q ∧ w = paramW t q r :=
  ⟨fun hr ↦
    let hz := relation_parameters_ne_zero t u v w hc hr
    ⟨v 0, v 3, w 0, hz.1, hz.2.1, hz.2.2, relation_reconstruct t u v w hc hr⟩,
    fun ⟨p, q, r, hp, hq, hr, hu, hv, hw⟩ ↦
      hu.symm ▸ hv.symm ▸ hw.symm ▸ relation_param t p q r hc.2.2.1 hc.2.2.2 hp hq hr⟩

/-- The parameters are read back as `v₁,v₄,w₁`, without any nonzero assumptions. -/
theorem param_readback (t : Target K) (p q r : K) :
    (paramV t p q 0, paramV t p q 3, paramW t q r 0) = (p, q, r) := rfl

/-- Equal output blocks have equal parameters, even outside the chart. -/
theorem param_injective (t : Target K) (p q r p' q' r' : K)
    (h : paramU t p r = paramU t p' r' ∧ paramV t p q = paramV t p' q' ∧
      paramW t q r = paramW t q' r') : p = p' ∧ q = q' ∧ r = r' :=
  ⟨congrFun h.2.1 0, congrFun h.2.1 3, congrFun h.2.2 0⟩

/-- This chart has actual source inputs over every field, including characteristic two. -/
theorem chart_fromInputs_control :
    Chart (fromInputs ![(1 : K), 1, 0, 1, 1] ![1, 0, 0, 1, 1] ![1, 0, 1, 1, 1]) := by
  norm_num [Chart, fromInputs, pivotE, pivotJ, minorL]

/-- The chart equivalence applies directly to the source's established nine core equations. -/
theorem coreA_iff_exists_parameters (x y z u v w : Fin 5 → K)
    (hc : Chart (fromInputs x y z)) :
    CoreA x y z u v w ↔ ∃ p q r : K, p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧
      (fun i : Fin 4 ↦ u i.castSucc) = paramU (fromInputs x y z) p r ∧
      (fun i : Fin 4 ↦ v i.castSucc) = paramV (fromInputs x y z) p q ∧
      (fun i : Fin 4 ↦ w i.castSucc) = paramW (fromInputs x y z) q r :=
  (relation_fromInputs x y z u v w).symm.trans
    (relation_iff_exists_parameters (fromInputs x y z) _ _ _ hc)

/-- The last chart pivot is a product of two target minors. -/
theorem pivotE_factor (t : Target K) :
    pivotE t = (t.b * t.i - t.c * t.h) * (t.d * t.b - t.a * t.e) := by
  simp only [pivotE, pivotJ, minorL]
  ring

end IntegrableSystems.Simplex.TrackT.RawACoreParametrization
