module

public import IntegrableSystems.Simplex.TGL2BirCurveFinal.Main

/-!
# Birational curve families: the diagonal entries have degree at most one

Let `A(t) = [[a(t), b(t)], [c(t), d(t)]]` (`curveBlock a b c d`) be a polynomial family on the
affine line over an algebraically closed field, with lower-left entry `c = c₁ t + c₀`, `c₁ ≠ 0`
(after `TGL2BirCurveClass.birationalClaim_hyp_natDegree_le_one` this is the case of a curve
family whose lower-left entry is not constant). The only hypothesis on the local equation is
that the given map `R` produces a solution at a generic input (`hE`); uniqueness is not used.

* `natDegree_upperLeft_le_one`: if `a ≠ 0`, `d ≠ 0` and `det A ≠ 0`, then `deg a ≤ 1`.
  Fix generic `x, z` and vary `y`. Entries `(2,0)`, `(1,0)`, `(0,0)` read
  `c(v) = a(x) d(z) c(y) + c(x) c(z)`, `c(u) a(v) = N(y)` with `N` affine, and
  `a(u) a(v) = a(x) a(y)`. So `v = V(y)` is affine, `u = Q(y) / P(y)` with `P = a ∘ V`, and after
  clearing denominators `Σ aₖ Qᵏ P^(m-k) = a(x) a(y) P^(m-1)` as polynomials in `y`. If
  `m = deg a ≥ 2`, then at a root `y₀` of `P` this forces `Q(y₀) = 0`, hence `N(y₀) = 0`
  (`eval_eq_zero_of_hom`). Taking `y₀ = V⁻¹(r₀)` for a root `r₀` of `a` gives
  `b(z) c(r₀) = c(x) (b(z) c(z) - a(z) d(z))` for generic `x, z`; two values of `x` give
  `det A(z) = 0`.
* `natDegree_lowerRight_le_one_of_zero`: if `a = 0`, `b ≠ 0`, `d ≠ 0`, then `deg d ≤ 1`.
  Now `v` is independent of `y`, `w = W(y)` is affine and entry `(2,2)` is the polynomial
  identity `d(v) · d ∘ W = d(z) · d`. Leading coefficients give
  `b(x)^q d(z)^(q-1) = d(v)^(q-1)` for generic `x, z`, hence everywhere; at a root `ζ` of `d`
  this forces `c(ζ) = 0`, so the roots of `d` all lie at `c = 0`. Evaluating the identity at that
  root gives `c(z) d(x) = 0`, false for generic `x, z`.

The symmetric bounds (`deg d ≤ 1`, resp. `deg a ≤ 1` when `d = 0`) follow from the symmetry
`a ↔ d` of the local equation (`CurveSymm.lean`).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass3

open Polynomial
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic (Generically)
open IntegrableSystems.Simplex.TGL2BirCurveGeneric.Classification (curveBlock)
open IntegrableSystems.Simplex.TGL2BirCurveClass (entry31 entry21 entry32 eval_aeval_X
  generically_slice_mid generically_eval_ne_zero infinite_of_finite_not infinite_inter_ne_zero)

variable {K : Type*} [Field K]

/-! ### Entries and helpers -/

section Entries

variable (a b c d : K[X]) {q q' : Triple K} (h : LocalEquation (curveBlock a b c d) q q')
include h

/-- Entry `(0,0)`: `a(u) a(v) = a(x) a(y)`. -/
theorem entry00 : a.eval q'.1 * a.eval q'.2.1 = a.eval q.1 * a.eval q.2.1 := by
  have e := congrFun (congrFun h 0) 0
  simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ, curveBlock] at e
  linear_combination e

/-- Entry `(2,2)`: `d(v) d(w) = d(y) d(z)`. -/
theorem entry22d : d.eval q'.2.1 * d.eval q'.2.2 = d.eval q.2.1 * d.eval q.2.2 := by
  have e := congrFun (congrFun h 2) 2
  simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ, curveBlock] at e
  linear_combination e

end Entries

/-- Evaluation of a polynomial composed into a multivariate polynomial. -/
theorem eval_aeval {σ : Type*} (f : MvPolynomial σ K) (p : K[X]) (pt : σ → K) :
    MvPolynomial.eval pt (aeval f p) = p.eval (MvPolynomial.eval pt f) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n r => simp

theorem exists_eval_ne_zero [Infinite K] {p : K[X]} (hp : p ≠ 0) : ∃ t, p.eval t ≠ 0 := by
  by_contra hne
  push_neg at hne
  exact hp (eq_zero_of_infinite_isRoot p (Set.infinite_univ.mono fun t _ ↦ hne t))

section Affine

variable {c : K[X]} {c₁ c₀ : K} (hc : c = C c₁ * X + C c₀) (hc₁ : c₁ ≠ 0)
include hc

theorem eval_affine (t : K) : c.eval t = c₁ * t + c₀ := by simp [hc]

include hc₁ in
theorem affine_injective {s t : K} (h : c.eval s = c.eval t) : s = t := by
  rw [eval_affine hc, eval_affine hc] at h
  exact mul_left_cancel₀ hc₁ (add_right_cancel h)

include hc₁ in
/-- The point where an affine polynomial takes a given value. -/
theorem eval_affine_inv (r : K) : c.eval ((r - c₀) / c₁) = r := by
  rw [eval_affine hc]
  field_simp
  ring

end Affine

/-! ### Clearing denominators at a root -/

section Hom

/-- The homogenization `Σ fᵢ Qⁱ P^(m-i)` of `f` (of natural degree `m`) at `(Q, P)`. -/
noncomputable def homPoly (f P Q : K[X]) : K[X] :=
  ∑ i ∈ Finset.range (f.natDegree + 1), C (f.coeff i) * Q ^ i * P ^ (f.natDegree - i)

theorem eval_homPoly (f P Q : K[X]) (y : K) :
    (homPoly f P Q).eval y = ∑ i ∈ Finset.range (f.natDegree + 1),
      f.coeff i * Q.eval y ^ i * P.eval y ^ (f.natDegree - i) := by
  simp [homPoly, eval_finsetSum]

/-- `P^m f(Q/P) = Σ fᵢ Qⁱ P^(m-i)` where `P ≠ 0`. -/
theorem pow_mul_eval_div (f : K[X]) {P Q : K} (hP : P ≠ 0) :
    P ^ f.natDegree * f.eval (Q / P) = ∑ i ∈ Finset.range (f.natDegree + 1),
      f.coeff i * Q ^ i * P ^ (f.natDegree - i) := by
  rw [eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hk : f.natDegree = i + (f.natDegree - i) := by omega
  conv_lhs => rw [hk, pow_add, div_pow]
  field_simp

/-- At a root of `P` the homogenization is `lc(f) Q^m`. -/
theorem eval_homPoly_of_root (f P Q : K[X]) {y : K} (hy : P.eval y = 0) :
    (homPoly f P Q).eval y = f.leadingCoeff * Q.eval y ^ f.natDegree := by
  rw [eval_homPoly, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
    Finset.sum_eq_zero, zero_add]
  · rfl
  · intro i hi
    have hi' : f.natDegree - i ≠ 0 := by
      have := Finset.mem_range.mp hi
      omega
    rw [hy, zero_pow hi', mul_zero]

/-- **Clearing denominators at a root.** If `f(Q/P) · P = G` at infinitely many points where
`P ≠ 0` and `deg f ≥ 2`, then `Q` vanishes at every root of `P`. -/
theorem eval_eq_zero_of_hom {f P Q G : K[X]} (hm : 2 ≤ f.natDegree) {S : Set K}
    (hS : S.Infinite)
    (h : ∀ y ∈ S, P.eval y ≠ 0 ∧ f.eval (Q.eval y / P.eval y) * P.eval y = G.eval y)
    {y₀ : K} (hy₀ : P.eval y₀ = 0) : Q.eval y₀ = 0 := by
  set E := homPoly f P Q - G * P ^ (f.natDegree - 1)
  have hE : E = 0 := by
    refine eq_zero_of_infinite_isRoot E (hS.mono fun y hy ↦ ?_)
    obtain ⟨hP, he⟩ := h y hy
    have hk : P.eval y ^ f.natDegree = P.eval y * P.eval y ^ (f.natDegree - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    show E.eval y = 0
    simp only [E, eval_sub, eval_mul, eval_pow, eval_homPoly]
    rw [← pow_mul_eval_div f hP, ← he, hk]
    ring
  have e := congrArg (eval y₀) hE
  have hk : f.natDegree - 1 ≠ 0 := by omega
  rw [eval_sub, eval_homPoly_of_root f P Q hy₀, eval_mul, eval_pow, hy₀, zero_pow hk, mul_zero,
    sub_zero, eval_zero] at e
  have hlc : f.leadingCoeff ≠ 0 := by
    rw [Ne, leadingCoeff_eq_zero]
    rintro rfl
    simp at hm
  exact pow_eq_zero_iff (by omega) |>.mp ((mul_eq_zero.mp e).resolve_left hlc)

end Hom

/-! ### The upper-left entry -/

section UpperLeft

variable {a b c d : K[X]} {c₁ c₀ : K} (hc : c = C c₁ * X + C c₀) (hc₁ : c₁ ≠ 0)
  {R : Triple K → Triple K}
include hc hc₁

/-- The key relation at one pair of outer labels. -/
theorem upperLeft_relation (hm : 2 ≤ a.natDegree) {r₀ : K} (hr₀ : a.eval r₀ = 0) {x z : K}
    (hx : a.eval x ≠ 0) (hz : d.eval z ≠ 0)
    (hS : {y | LocalEquation (curveBlock a b c d) (x, y, z) (R (x, y, z))}.Infinite) :
    b.eval z * c.eval r₀ = c.eval x * (b.eval z * c.eval z - a.eval z * d.eval z) := by
  set α := a.eval x * d.eval z with hα
  have hα0 : α ≠ 0 := mul_ne_zero hx hz
  set V : K[X] := C α * X + C ((α * c₀ + c.eval x * c.eval z - c₀) / c₁) with hVdef
  have hV (y : K) : c.eval (V.eval y) = α * c.eval y + c.eval x * c.eval z := by
    rw [eval_affine hc, eval_affine hc]
    simp only [hVdef, eval_add, eval_mul, eval_C, eval_X]
    field_simp
    ring
  set P := a.comp V with hPdef
  set N : K[X] := C (a.eval x * b.eval z) * c + C (a.eval z * c.eval x) with hNdef
  set Q : K[X] := C c₁⁻¹ * (N - C c₀ * P) with hQdef
  have hVdeg : V.natDegree = 1 := natDegree_linear hα0
  have hP0 : P ≠ 0 := by
    intro h0
    have := congrArg natDegree h0
    rw [hPdef, natDegree_comp, hVdeg, mul_one, natDegree_zero] at this
    omega
  have key : ∀ y ∈ {y | y ∈ {y | LocalEquation (curveBlock a b c d) (x, y, z) (R (x, y, z))} ∧
      P.eval y ≠ 0}, P.eval y ≠ 0 ∧
        a.eval (Q.eval y / P.eval y) * P.eval y = (C (a.eval x) * a).eval y := by
    rintro y ⟨hy, hPy⟩
    refine ⟨hPy, ?_⟩
    have h31 := entry31 a b c d hy
    have h21 := entry21 a b c d hy
    have h00 := entry00 a b c d hy
    simp only at h31 h21 h00
    have hv : (R (x, y, z)).2.1 = V.eval y := affine_injective hc hc₁ (by rw [h31, hV])
    have hPv : P.eval y = a.eval (R (x, y, z)).2.1 := by rw [hPdef, eval_comp, hv]
    have hu : (R (x, y, z)).1 = Q.eval y / P.eval y := by
      have hcu : c.eval (R (x, y, z)).1 * P.eval y = N.eval y := by
        rw [hPv, h21, hNdef]
        simp only [eval_add, eval_mul, eval_C]
        ring
      rw [eval_affine hc] at hcu
      rw [eq_div_iff hPy, hQdef]
      simp only [eval_mul, eval_sub, eval_C]
      rw [← hcu]
      field_simp
      ring
    rw [← hu, hPv, h00, eval_mul, eval_C]
  have hS' := infinite_inter_ne_zero hS hP0
  set y₀ := (r₀ - ((α * c₀ + c.eval x * c.eval z - c₀) / c₁)) / α
  have hVy₀ : V.eval y₀ = r₀ := by
    simp only [hVdef, eval_add, eval_mul, eval_C, eval_X, y₀]
    field_simp
    ring
  have hPy₀ : P.eval y₀ = 0 := by rw [hPdef, eval_comp, hVy₀, hr₀]
  have hQ := eval_eq_zero_of_hom hm hS' key hPy₀
  have hN : N.eval y₀ = 0 := by
    simp only [hQdef, eval_mul, eval_sub, eval_C, hPy₀, mul_zero, sub_zero] at hQ
    exact (mul_eq_zero.mp hQ).resolve_left (inv_ne_zero hc₁)
  have hr := hV y₀
  rw [hVy₀] at hr
  simp only [hNdef, eval_add, eval_mul, eval_C] at hN
  linear_combination (b.eval z) * hr + (d.eval z) * hN + (b.eval z * c.eval y₀) * hα

variable [IsAlgClosed K]

/-- **The upper-left entry of a curve family with a coordinate lower-left entry has degree at
most one.** Only generic existence of an output is used. -/
theorem natDegree_upperLeft_le_one (ha : a ≠ 0) (hd : d ≠ 0) (hdet : a * d - b * c ≠ 0)
    (hE : Generically fun q : Fin 3 → K ↦
      LocalEquation (curveBlock a b c d) (q 0, q 1, q 2) (R (q 0, q 1, q 2))) :
    a.natDegree ≤ 1 := by
  by_contra hm'
  have hm : 2 ≤ a.natDegree := by omega
  obtain ⟨r₀, hr₀⟩ := IsAlgClosed.exists_root a (by
    rw [degree_eq_natDegree ha]
    exact_mod_cast (by omega : a.natDegree ≠ 0))
  have hgen : Generically fun pt : Fin 2 → K ↦ b.eval (pt 1) * c.eval r₀ =
      c.eval (pt 0) * (b.eval (pt 1) * c.eval (pt 1) - a.eval (pt 1) * d.eval (pt 1)) :=
    ((generically_slice_mid (Pr := fun t ↦ LocalEquation (curveBlock a b c d) t (R t)) hE).and
      ((generically_eval_ne_zero ha 0).and (generically_eval_ne_zero hd 1))).mono
      fun pt ⟨hfin, hx, hz⟩ ↦
        upperLeft_relation hc hc₁ hm hr₀ hx hz (infinite_of_finite_not hfin)
  set F : MvPolynomial (Fin 2) K :=
    aeval (MvPolynomial.X 1) b * MvPolynomial.C (c.eval r₀) -
      aeval (MvPolynomial.X 0) c * aeval (MvPolynomial.X 1) (b * c - a * d)
  have hF : F = 0 := TGL2BirCurveFinal.eq_zero_of_generically (hgen.mono fun pt hpt ↦ by
    simp only [F, map_sub, map_mul, MvPolynomial.eval_C, eval_aeval_X, eval_sub, eval_mul]
    rw [hpt]
    ring)
  have hdet' : b * c - a * d ≠ 0 := fun h0 ↦ hdet (by linear_combination -h0)
  obtain ⟨z₀, hz₀⟩ := exists_eval_ne_zero hdet'
  have ev (x : K) : b.eval z₀ * c.eval r₀ - c.eval x * (b * c - a * d).eval z₀ = 0 := by
    have e := congrArg (MvPolynomial.eval ![x, z₀]) hF
    simpa [F, eval_aeval_X] using e
  have e1 := ev ((0 - c₀) / c₁)
  have e2 := ev ((1 - c₀) / c₁)
  rw [eval_affine_inv hc hc₁] at e1 e2
  exact hz₀ (by linear_combination e1 - e2)

end UpperLeft

/-! ### The lower-right entry when the upper-left entry vanishes -/

section ZeroCorner

variable {b c d : K[X]} {c₁ c₀ : K} (hc : c = C c₁ * X + C c₀) (hc₁ : c₁ ≠ 0)
  {R : Triple K → Triple K}
include hc hc₁

/-- The middle output label `v` of the zero-corner family. -/
noncomputable def cornerV (c₁ c₀ : K) (c : K[X]) (x z : K) : K := (c.eval x * c.eval z - c₀) / c₁

/-- The affine map `y ↦ w` of the zero-corner family at outer labels `x, z`. -/
noncomputable def cornerW (b c d : K[X]) (c₁ c₀ : K) (x z : K) : K[X] :=
  C (b.eval x * d.eval z / d.eval (cornerV c₁ c₀ c x z)) * X +
    C (((d.eval z * b.eval x * c₀ + c.eval z * d.eval x) / d.eval (cornerV c₁ c₀ c x z) - c₀) /
      c₁)

/-- The polynomial identity `d(v) · d ∘ W = d(z) · d` at one pair of outer labels. -/
theorem corner_identity {x z : K} (hx : b.eval x ≠ 0)
    (hz : d.eval z ≠ 0)
    (hS : {y | LocalEquation (curveBlock 0 b c d) (x, y, z) (R (x, y, z))}.Infinite) :
    d.eval (cornerV c₁ c₀ c x z) ≠ 0 ∧
      C (d.eval (cornerV c₁ c₀ c x z)) * d.comp (cornerW b c d c₁ c₀ x z) = C (d.eval z) * d := by
  set v₀ := cornerV c₁ c₀ c x z with hv₀def
  have hv₀ : c.eval v₀ = c.eval x * c.eval z := eval_affine_inv hc hc₁ _
  have hv (y : K) (hy : LocalEquation (curveBlock 0 b c d) (x, y, z) (R (x, y, z))) :
      (R (x, y, z)).2.1 = v₀ := by
    have h31 := entry31 0 b c d hy
    simp only [eval_zero, zero_mul, zero_add] at h31
    exact affine_injective hc hc₁ (by rw [h31, hv₀])
  have hδ : d.eval v₀ ≠ 0 := by
    intro hδ
    set L : K[X] := C (d.eval z * b.eval x) * c + C (c.eval z * d.eval x)
    have hL : L = 0 := by
      refine eq_zero_of_infinite_isRoot L (hS.mono fun y hy ↦ ?_)
      have h32 := entry32 0 b c d hy
      simp only at h32
      rw [hv y hy, hδ, zero_mul] at h32
      show L.eval y = 0
      simp only [L, eval_add, eval_mul, eval_C]
      linear_combination -h32
    have e1 := congrArg (eval ((0 - c₀) / c₁)) hL
    have e2 := congrArg (eval ((1 - c₀) / c₁)) hL
    simp only [L, eval_add, eval_mul, eval_C, eval_zero, eval_affine_inv hc hc₁] at e1 e2
    exact mul_ne_zero hz hx (by linear_combination e2 - e1)
  refine ⟨hδ, ?_⟩
  set W := cornerW b c d c₁ c₀ x z with hWdef
  have hW (y : K) : c.eval (W.eval y) =
      (d.eval z * c.eval y * b.eval x + c.eval z * d.eval x) / d.eval v₀ := by
    rw [eval_affine hc, eval_affine hc]
    simp only [hWdef, cornerW, ← hv₀def, eval_add, eval_mul, eval_C, eval_X]
    field_simp
    ring
  refine eq_of_infinite_eval_eq _ _ (hS.mono fun y hy ↦ ?_)
  have h32 := entry32 0 b c d hy
  have h22 := entry22d 0 b c d hy
  simp only at h32 h22
  rw [hv y hy] at h32 h22
  have hw : (R (x, y, z)).2.2 = W.eval y := by
    refine affine_injective hc hc₁ ?_
    rw [hW, eq_div_iff hδ, ← h32]
    ring
  show (C (d.eval v₀) * d.comp W).eval y = (C (d.eval z) * d).eval y
  rw [eval_mul, eval_comp, eval_C, ← hw, h22, eval_mul, eval_C]
  ring

/-- Leading coefficients of the corner identity. -/
theorem corner_leading (hb : b ≠ 0) (hd : d ≠ 0) {x z : K} (hx : b.eval x ≠ 0)
    (hz : d.eval z ≠ 0)
    (hS : {y | LocalEquation (curveBlock 0 b c d) (x, y, z) (R (x, y, z))}.Infinite) :
    b.eval x ^ d.natDegree * d.eval z ^ (d.natDegree - 1) =
      d.eval (cornerV c₁ c₀ c x z) ^ (d.natDegree - 1) := by
  obtain ⟨hδ, hid⟩ := corner_identity hc hc₁ hx hz hS
  set δ := d.eval (cornerV c₁ c₀ c x z)
  set σ := b.eval x * d.eval z / δ
  have hσ : σ ≠ 0 := div_ne_zero (mul_ne_zero hx hz) hδ
  have hWdeg : (cornerW b c d c₁ c₀ x z).natDegree = 1 := natDegree_linear hσ
  have hWlc : (cornerW b c d c₁ c₀ x z).leadingCoeff = σ := leadingCoeff_linear hσ
  have hl := congrArg leadingCoeff hid
  rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_C,
    leadingCoeff_comp (by rw [hWdeg]; exact one_ne_zero), hWlc] at hl
  have hlc : d.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hd
  have h1 : δ * σ ^ d.natDegree = d.eval z := by
    have := hl
    rw [show δ * (d.leadingCoeff * σ ^ d.natDegree) = d.leadingCoeff * (δ * σ ^ d.natDegree) by
      ring, mul_comm (d.eval z)] at this
    exact mul_left_cancel₀ hlc this
  by_cases hq : d.natDegree = 0
  · rw [hq]; simp
  obtain ⟨k, hk⟩ : ∃ k, d.natDegree = k + 1 := ⟨d.natDegree - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel]
  rw [hk] at h1
  have hσδ : σ * δ = b.eval x * d.eval z := div_mul_cancel₀ _ hδ
  have h3 : (b.eval x ^ (k + 1) * d.eval z ^ k) * d.eval z = δ ^ k * d.eval z :=
    calc (b.eval x ^ (k + 1) * d.eval z ^ k) * d.eval z = (b.eval x * d.eval z) ^ (k + 1) := by
          ring
      _ = (σ * δ) ^ (k + 1) := by rw [hσδ]
      _ = (δ * σ ^ (k + 1)) * δ ^ k := by ring
      _ = δ ^ k * d.eval z := by rw [h1]; ring
  exact mul_right_cancel₀ hz h3

variable [IsAlgClosed K]

/-- **In the zero-corner family the lower-right entry has degree at most one.** -/
theorem natDegree_lowerRight_le_one_of_zero (hb : b ≠ 0) (hd : d ≠ 0)
    (hE : Generically fun q : Fin 3 → K ↦
      LocalEquation (curveBlock 0 b c d) (q 0, q 1, q 2) (R (q 0, q 1, q 2))) :
    d.natDegree ≤ 1 := by
  by_contra hq'
  have hq : 2 ≤ d.natDegree := by omega
  have hslice := generically_slice_mid (Pr := fun t ↦ LocalEquation (curveBlock 0 b c d) t (R t)) hE
  -- the leading-coefficient relation holds generically, hence everywhere
  set dd : K[X] := d.comp (C c₁⁻¹ * (X - C c₀))
  have hdd (r : K) : dd.eval r = d.eval ((r - c₀) / c₁) := by
    simp only [dd, eval_comp, eval_mul, eval_sub, eval_C, eval_X]
    rw [div_eq_inv_mul]
  set F : MvPolynomial (Fin 2) K :=
    aeval (MvPolynomial.X 0) b ^ d.natDegree * aeval (MvPolynomial.X 1) d ^ (d.natDegree - 1) -
      aeval (aeval (MvPolynomial.X 0) c * aeval (MvPolynomial.X 1) c) dd ^ (d.natDegree - 1)
  have hF : F = 0 := TGL2BirCurveFinal.eq_zero_of_generically
    ((hslice.and ((generically_eval_ne_zero hb 0).and (generically_eval_ne_zero hd 1))).mono
      fun pt ⟨hfin, hx, hz⟩ ↦ by
        have e := corner_leading hc hc₁ hb hd hx hz (infinite_of_finite_not hfin)
        simp only [F, map_sub, map_mul, map_pow, eval_aeval_X, eval_aeval, hdd,
          MvPolynomial.eval_X]
        rw [sub_eq_zero, e]
        rfl)
  have ev (x ζ : K) : b.eval x ^ d.natDegree * d.eval ζ ^ (d.natDegree - 1) =
      d.eval ((c.eval x * c.eval ζ - c₀) / c₁) ^ (d.natDegree - 1) := by
    have e := congrArg (MvPolynomial.eval ![x, ζ]) hF
    simp only [F, map_sub, map_mul, map_pow, eval_aeval_X, eval_aeval, hdd, map_zero,
      sub_eq_zero] at e
    simpa using e
  have hq1 : d.natDegree - 1 ≠ 0 := by omega
  -- every root of `d` lies at `c = 0`
  have hroot : ∀ ζ, d.eval ζ = 0 → c.eval ζ = 0 := by
    intro ζ hζ
    by_contra hcζ
    apply hd
    refine eq_zero_of_infinite_isRoot d (Set.infinite_univ.mono fun t _ ↦ ?_)
    have e := ev (((c.eval t / c.eval ζ) - c₀) / c₁) ζ
    rw [hζ, zero_pow hq1, mul_zero, eval_affine_inv hc hc₁, div_mul_cancel₀ _ hcζ] at e
    have ht : (c.eval t - c₀) / c₁ = t := by
      rw [eval_affine hc]
      field_simp
      ring
    rw [ht] at e
    exact pow_eq_zero_iff hq1 |>.mp e.symm
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root d (by
    rw [degree_eq_natDegree hd]
    exact_mod_cast (by omega : d.natDegree ≠ 0))
  have hcζ := hroot ζ hζ
  have hc0 : c ≠ 0 := by
    intro h0
    have := congrArg (fun p : K[X] ↦ p.coeff 1) h0
    simp [hc] at this
    exact hc₁ this
  obtain ⟨pt, ⟨hfin, hx, hz⟩, hdx, hcz⟩ :=
    ((hslice.and ((generically_eval_ne_zero hb 0).and (generically_eval_ne_zero hd 1))).and
      ((generically_eval_ne_zero hd 0).and (generically_eval_ne_zero hc0 1))).exists_point
  obtain ⟨hδ, hid⟩ := corner_identity hc hc₁ hx hz (infinite_of_finite_not hfin)
  have e := congrArg (eval ζ) hid
  rw [eval_mul, eval_mul, eval_C, eval_C, eval_comp, hζ, mul_zero,
    mul_eq_zero] at e
  have hWζ := hroot _ (e.resolve_left hδ)
  rw [eval_affine hc] at hWζ
  simp only [cornerW, eval_add, eval_mul, eval_C, eval_X] at hWζ
  rw [eval_affine hc] at hcζ
  have hζ' : ζ = -c₀ / c₁ := by field_simp; linear_combination hcζ
  rw [hζ'] at hWζ
  field_simp at hWζ
  apply mul_ne_zero hcz hdx
  linear_combination hWζ

end ZeroCorner

end IntegrableSystems.Simplex.GaugeClass3
