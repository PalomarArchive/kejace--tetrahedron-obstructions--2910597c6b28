module

public import IntegrableSystems.Simplex.TrackT.RationalJetAlgebra
public import IntegrableSystems.Simplex.TrackT.FiniteFieldRationalTangentCriterion

/-!
# All finite-order rational tetrahedron jets on the original background chart

The local map embeds finite coefficient arrays, applies the literal rational formula,
and truncates at every call. Finite-prefix compatibility proves that these genuine jet
paths are projections of the formal-series paths. Every original local denominator is
a unit exactly on the unchanged scalar background chart; all higher coefficients are free.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TrackT.RationalJetTetrahedron

open MvPolynomial RefactorizationPrinciple RationalTripleCharts RationalDifferentialTetrahedron
open RationalJetAlgebra

variable {K : Type*} [Field K]

/-- Apply a coordinate map to a literal triple. -/
def mapTriple {X Y : Type*} (f : X → Y) (q : Triple X) : Triple Y :=
  (f q.1, f q.2.1, f q.2.2)

private theorem vector_mapTriple {X Y : Type*} (f : X → Y) (q : Triple X) :
    tripleVector (mapTriple f q) = f ∘ tripleVector q := by
  funext i
  fin_cases i <;> rfl

private theorem mapTriple_read {X Y : Type*} (f : X → Y) (s : State X) (i j k : Fin 6) :
    mapTriple f (readTriple s i j k) = readTriple (f ∘ s) i j k := rfl

private theorem map_onTriple {X Y : Type*} (f : X → Y)
    (R : Triple X → Triple X) (T : Triple Y → Triple Y)
    (h : ∀ q, mapTriple f (R q) = T (mapTriple f q)) (s : State X) (i j k : Fin 6) :
    f ∘ onTriple R i j k s = onTriple T i j k (f ∘ s) := by
  have he := h (readTriple s i j k)
  rw [mapTriple_read] at he
  have h0 := congrArg Prod.fst he
  have h1 := congrArg (fun q ↦ q.2.1) he
  have h2 := congrArg (fun q ↦ q.2.2) he
  simp only [mapTriple] at h0 h1 h2
  simp only [onTriple, Function.comp_update, h0, h1, h2]

private theorem map_paths {X Y : Type*} (f : X → Y)
    (R : Triple X → Triple X) (T : Triple Y → Triple Y)
    (h : ∀ q, mapTriple f (R q) = T (mapTriple f q)) (s : State X) :
    f ∘ leftPath R s = leftPath T (f ∘ s) ∧
      f ∘ rightPath R s = rightPath T (f ∘ s) := by
  constructor <;> simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
    map_onTriple f R T h]

private theorem map_inputs {X Y : Type*} (f : X → Y)
    (R : Triple X → Triple X) (T : Triple Y → Triple Y)
    (h : ∀ q, mapTriple f (R q) = T (mapTriple f q)) (s : State X) (i : Fin 4) :
    mapTriple f (leftInputs R s i) = leftInputs T (f ∘ s) i ∧
      mapTriple f (rightInputs R s i) = rightInputs T (f ∘ s) i := by
  fin_cases i <;> simp [leftInputs, rightInputs, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
    mapTriple_read, ← map_onTriple f R T h]

/-- The actual order-`n` local jet update. Truncation occurs after each local rational call. -/
def jetMap (n : ℕ) (P Q : Fin 3 → MvPolynomial (Fin 3) K)
    (q : Triple (Jet K n)) : Triple (Jet K n) :=
  mapTriple (project n) (ringMap PowerSeries.C P Q (mapTriple (embed n) q))

/-- Finite projection commutes with the actual local update, independently of all
discarded coefficients. This proves genuine finite-jet composition compatibility. -/
theorem project_ringMap (n : ℕ) (P Q : Fin 3 → MvPolynomial (Fin 3) K)
    (q : Triple (PowerSeries K)) :
    mapTriple (project n) (ringMap PowerSeries.C P Q q) =
      jetMap n P Q (mapTriple (project n) q) := by
  let x := tripleVector (mapTriple (embed n) (mapTriple (project n) q))
  let y := tripleVector q
  have hv (i : Fin 3) : AgreesThrough n (x i) (y i) := by
    fin_cases i <;> exact agreesThrough_embed_project n _
  have he (i : Fin 3) :
      project n (eval₂ PowerSeries.C x (P i) * Ring.inverse (eval₂ PowerSeries.C x (Q i))) =
        project n (eval₂ PowerSeries.C y (P i) * Ring.inverse (eval₂ PowerSeries.C y (Q i))) := by
    apply (agreesThrough_iff_project n _ _).mp
    rw [ring_inverse_series, ring_inverse_series]
    exact agreesThrough_mul (agreesThrough_eval n (P i) x y hv)
      (agreesThrough_inv (agreesThrough_eval n (Q i) x y hv))
  exact Prod.ext (he 0).symm (Prod.ext (he 1).symm (he 2).symm)

/-- Both paths with truncation after every call equal the projection of the actual
formal-series paths. Arbitrary higher series coefficients cannot affect either finite jet. -/
theorem project_paths (n : ℕ) (P Q : Fin 3 → MvPolynomial (Fin 3) K)
    (s : State (PowerSeries K)) :
    project n ∘ leftPath (ringMap PowerSeries.C P Q) s =
        leftPath (jetMap n P Q) (project n ∘ s) ∧
      project n ∘ rightPath (ringMap PowerSeries.C P Q) s =
        rightPath (jetMap n P Q) (project n ∘ s) :=
  map_paths (project n) _ _ (project_ringMap n P Q) s

/-- The actual formal-series update has the original scalar update as its background. -/
theorem background_ringMap (P Q : Fin 3 → MvPolynomial (Fin 3) K)
    (q : Triple (PowerSeries K)) :
    mapTriple PowerSeries.constantCoeff (ringMap PowerSeries.C P Q q) =
      rationalMap P Q (mapTriple PowerSeries.constantCoeff q) := by
  have hv := vector_mapTriple PowerSeries.constantCoeff q
  simp only [mapTriple] at hv
  simp only [mapTriple, ringMap, rationalMap, constantCoeff_quotient, constantCoeff_eval]
  rw [hv]

/-- The background coefficient of each finite update follows the original scalar map. -/
theorem background_jetMap (n : ℕ) (P Q : Fin 3 → MvPolynomial (Fin 3) K)
    (q : Triple (Jet K n)) :
    mapTriple (fun v : Jet K n ↦ v 0) (jetMap n P Q q) =
      rationalMap P Q (mapTriple (fun v : Jet K n ↦ v 0) q) := by
  have he := background_ringMap P Q (mapTriple (embed n) q)
  simpa only [jetMap, mapTriple, project, Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff,
    constantCoeff_embed] using he

/-- The actual three polynomial denominators, evaluated in the embedded finite jets. -/
def JetUnitChart (n : ℕ) (Q : Fin 3 → MvPolynomial (Fin 3) K)
    (q : Triple (Jet K n)) : Prop := UnitChart PowerSeries.C Q (mapTriple (embed n) q)

theorem jetUnitChart_iff (n : ℕ) (Q : Fin 3 → MvPolynomial (Fin 3) K)
    (q : Triple (Jet K n)) :
    JetUnitChart n Q q ↔ LocalChart Q (mapTriple (fun v : Jet K n ↦ v 0) q) := by
  simp only [JetUnitChart, UnitChart, LocalChart, unit_eval_iff]
  have he : PowerSeries.constantCoeff ∘ tripleVector (mapTriple (embed n) q) =
      tripleVector (mapTriple (fun v : Jet K n ↦ v 0) q) := by
    funext i
    fin_cases i <;> exact constantCoeff_embed n _
  rw [he]

/-- All eight actual finite-jet unit charts are exactly the original scalar path domain.
No higher coefficient and no variation is constrained by the denominator conditions. -/
theorem jet_pathsDomain_iff (n : ℕ) (P Q : Fin 3 → MvPolynomial (Fin 3) K)
    (s : State (Jet K n)) :
    PathsDomain (jetMap n P Q) (JetUnitChart n Q) s ↔
      PathsDomain (rationalMap P Q) (LocalChart Q) (fun i ↦ s i 0) := by
  simp only [PathsDomain, jetUnitChart_iff]
  have hi := map_inputs (fun v : Jet K n ↦ v 0) _ _ (background_jetMap n P Q) s
  simp only [(hi _).1, (hi _).2, Function.comp_def]

/-- Original scalar rational equality over an infinite field lifts to every finite jet
order, with arbitrary higher coefficients and the unchanged original background domain. -/
theorem jet_tetrahedron [Infinite K] (n : ℕ)
    (P Q : Fin 3 → MvPolynomial (Fin 3) K)
    (hne : ∃ x : State K, PathsDomain (rationalMap P Q) (LocalChart Q) x)
    (hTE : ∀ x : State K, PathsDomain (rationalMap P Q) (LocalChart Q) x →
      leftPath (rationalMap P Q) x = rightPath (rationalMap P Q) x)
    (s : State (Jet K n))
    (hs : PathsDomain (rationalMap P Q) (LocalChart Q) (fun i ↦ s i 0)) :
    leftPath (jetMap n P Q) s = rightPath (jetMap n P Q) s := by
  have hne' : ∃ x : State K,
      PathsDomain (ringMap (RingHom.id K) P Q) (UnitChart (RingHom.id K) Q) x := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, (scalar_pathsDomain_iff P Q x).mpr hx⟩
  have hTE' (x : State K)
      (hx : PathsDomain (ringMap (RingHom.id K) P Q) (UnitChart (RingHom.id K) Q) x) :
      leftPath (ringMap (RingHom.id K) P Q) x = rightPath (ringMap (RingHom.id K) P Q) x := by
    rw [ringMap_id_eq]
    exact hTE x ((scalar_pathsDomain_iff P Q x).mp hx)
  have hseries := RationalTripleCharts.tetrahedron_transfer P Q hne' hTE' PowerSeries.C
    (embed n ∘ s) ((RationalJetAlgebra.pathsDomain_iff P Q _).mpr
      (by simpa only [Function.comp_def, constantCoeff_embed] using hs))
  have hp := project_paths n P Q (embed n ∘ s)
  have hid : project n ∘ (embed n ∘ s) = s := by
    funext i
    exact project_embed n (s i)
  rw [hid] at hp
  exact hp.1.symm.trans ((congrArg (fun t ↦ project n ∘ t) hseries).trans hp.2)

/-- The same genuine finite-jet lift over finite fields under the numeric degree bound
on the original chart times each cleared path difference. -/
theorem jet_tetrahedron_finite [Fintype K] (n : ℕ)
    (P Q : Fin 3 → MvPolynomial (Fin 3) K)
    (hne : ∃ x : State K, PathsDomain (rationalMap P Q) (LocalChart Q) x)
    (hTE : ∀ x : State K, PathsDomain (rationalMap P Q) (LocalChart Q) x →
      leftPath (rationalMap P Q) x = rightPath (rationalMap P Q) x)
    (hd : FiniteFieldRationalTangentCriterion.ClearedPathDegreeBound P Q)
    (s : State (Jet K n))
    (hs : PathsDomain (rationalMap P Q) (LocalChart Q) (fun i ↦ s i 0)) :
    leftPath (jetMap n P Q) s = rightPath (jetMap n P Q) s := by
  have hseries := FiniteFieldRationalTangentCriterion.tetrahedron_transfer P Q hne hTE hd
    PowerSeries.C (embed n ∘ s) ((RationalJetAlgebra.pathsDomain_iff P Q _).mpr
      (by simpa only [Function.comp_def, constantCoeff_embed] using hs))
  have hp := project_paths n P Q (embed n ∘ s)
  have hid : project n ∘ (embed n ∘ s) = s := by
    funext i
    exact project_embed n (s i)
  rw [hid] at hp
  exact hp.1.symm.trans ((congrArg (fun t ↦ project n ∘ t) hseries).trans hp.2)

/-- A genuine second-order nonlinear contribution: two first-order input coefficients
create a second-order output although its scalar and first-order coefficients vanish. -/
theorem nonlinear_second_jet :
    jetMap 2 PolynomialDifferentialTetrahedron.nonlinearPolynomials (fun _ ↦ 1)
        (![0, 1, 0], 0, ![0, 1, 0]) =
      (![0, 1, 0], ![0, 0, 1], ![0, 1, 0]) := by
  have hX : project 2 (PowerSeries.X : PowerSeries ℚ) = ![0, 1, 0] := by
    funext i
    fin_cases i <;> norm_num [project, PowerSeries.coeff_X]
  have hXX : project 2 ((PowerSeries.X : PowerSeries ℚ) * PowerSeries.X) = ![0, 0, 1] := by
    rw [← pow_two]
    funext i
    fin_cases i <;> norm_num [project]
  have h0 : project 2 (0 : PowerSeries ℚ) = 0 := by
    funext i
    simp [project]
  have he := project_ringMap 2 PolynomialDifferentialTetrahedron.nonlinearPolynomials
    (fun _ ↦ 1) (PowerSeries.X, 0, PowerSeries.X)
  simpa [mapTriple, ringMap, PolynomialDifferentialTetrahedron.nonlinearPolynomials,
    tripleVector, hX, hXX, h0] using he.symm

end IntegrableSystems.Simplex.TrackT.RationalJetTetrahedron
