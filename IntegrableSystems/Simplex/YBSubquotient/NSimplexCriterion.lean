module

public import IntegrableSystems.Simplex.GaugeClass4.NGlobal.Global

/-!
# The arbitrary-`N` subquotient criterion for the functional `(N + 1)`-simplex equation

This file generalizes `YBSubquotient/Criterion.lean` (`N = 2`, tetrahedron descending to
Yang–Baxter) to **every simplex level `N + 1` (`N ≥ 1`)** over an arbitrary field `K`, building
directly on the arbitrary-`N` global gauge lemma (`GaugeClass4.NGlobal.gaugeLemmaOn_torus`) and
refactorization recovery (`NSimplex.Recovery`).

The mechanism has two mirror forms on the complete graph `K_{N+2}` with vertices `0, …, N + 1`:

1. **Right descent (face opposite vertex `0`, slots `1, …, N`):**
   - `embRightEdge : Edge N → Edge (N + 1)` shifts endpoints by `Fin.succ`, identifying `K_{N+1}`
     with the edges not incident to vertex `0` (`0 < e.lo`).
   - If the last `N` outputs of `R : (Fin (N + 1) → X) → (Fin (N + 1) → X)` descend along `π : X → Z`
     to `Y : (Fin N → Z) → (Fin N → Z)` (`DescendsRightN`), then the left and right `(N + 1)`-simplex
     paths of `R` project via `projRight π` to the left and right `N`-simplex paths of `Y`
     (`leftPath_projRight`, `rightPath_projRight`).
   - Whenever those `N`-simplex paths agree at `projRight π x` and the family `A` is fibre-left-rigid
     along `π` at `leftPath R x e` for every edge `e` not incident to `0` (`FibreLeftRigidAtN`),
     reverse-lexicographic peeling kills every torus scalar `(g t).2` and every `(g t).1` on
     triangles not containing vertex `0` (`peel_right_of_fibreLeftRigidAtN`).
   - The surviving scalars `(g t).1` on triangles `{0, b, c}` preserve the star product at vertex `0`
     (`star0_prod_tact`, an immediate consequence of `prod_sandwich_prefix`), so local uniqueness at
     the last step of `rightPath` (vertex `0`) recovers the star of `0` with **no** rigidity assumed
     on the star of `0` (`paths_eq_of_subquotient_right`, `isNSimplexMap_of_subquotient_right`).

2. **Left descent (face opposite vertex `N + 1`, slots `0, …, N - 1`):**
   - `embLeftEdge : Edge N → Edge (N + 1)` casts endpoints by `Fin.castSucc`, identifying `K_{N+1}`
     with the edges not incident to `Fin.last (N + 1)` (`e.hi < N + 1`).
   - Mirror descent (`DescendsLeftN`), lexicographic peeling under `FibreRightRigidAtN`
     (`peel_left_of_fibreRightRigidAtN`), and star-product invariance at `Fin.last (N + 1)`
     (`starLast_prod_tact`) recover the star of `Fin.last (N + 1)` via the last step of `leftPath`
     (`paths_eq_of_subquotient_left`, `isNSimplexMap_of_subquotient_left`).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.YBSubquotient

open Matrix IntegrableSystems.Simplex.NSimplex IntegrableSystems.Simplex.GaugeClass3.NGauge
open IntegrableSystems.Simplex.GaugeClass4.NGlobal

/-! ### Face embeddings, projections, and path transport -/

section TransportN

variable {N : ℕ} {X Z : Type*}

/-- Embed an edge of `K_{N+1}` into the face opposite vertex `0` of `K_{N+2}` (`0 < e.lo`). -/
def embRightEdge (e : Edge N) : Edge (N + 1) :=
  ⟨(e.1.1.succ, e.1.2.succ), Fin.succ_lt_succ_iff.mpr e.2⟩

/-- Embed an edge of `K_{N+1}` into the face opposite vertex `N + 1` of `K_{N+2}` (`e.hi < N + 1`). -/
def embLeftEdge (e : Edge N) : Edge (N + 1) :=
  ⟨(e.1.1.castSucc, e.1.2.castSucc), Fin.castSucc_lt_castSucc_iff.mpr e.2⟩

theorem not_incident_zero_embRightEdge (e : Edge N) : ¬ Incident (0 : Fin (N + 2)) (embRightEdge e) := by
  simp only [Incident, embRightEdge, Edge.lo, Edge.hi, Fin.val_zero, Fin.val_succ]
  omega

theorem not_incident_last_embLeftEdge (e : Edge N) :
    ¬ Incident (Fin.last (N + 1)) (embLeftEdge e) := by
  have h1 := e.1.1.isLt
  have h2 := e.1.2.isLt
  simp only [Incident, embLeftEdge, Edge.lo, Edge.hi, Fin.val_last, Fin.val_castSucc]
  omega

theorem incident_succ_embRightEdge_iff (v : Fin (N + 1)) (e : Edge N) :
    Incident v.succ (embRightEdge e) ↔ Incident v e := by
  simp only [Incident, embRightEdge, Edge.lo, Edge.hi, Fin.val_succ]
  omega

theorem incident_castSucc_embLeftEdge_iff (v : Fin (N + 1)) (e : Edge N) :
    Incident v.castSucc (embLeftEdge e) ↔ Incident v e := by
  simp only [Incident, embLeftEdge, Edge.lo, Edge.hi, Fin.val_castSucc]

theorem starEdge_succ_succ (v : Fin (N + 1)) (k : Fin N) :
    starEdge v.succ k.succ = embRightEdge (starEdge v k) := by
  apply Edge.ext_iff'.mpr
  have h1 := starEdge_spec v.succ k.succ
  have h2 := starEdge_spec v k
  have hlo : (embRightEdge (starEdge v k)).lo = (starEdge v k).lo + 1 := rfl
  have hhi : (embRightEdge (starEdge v k)).hi = (starEdge v k).hi + 1 := rfl
  rw [hlo, hhi]
  simp only [Fin.val_succ] at h1
  rcases h1 with ⟨h1a, h1b, h1c⟩ | ⟨h1a, h1b, h1c⟩ <;>
    rcases h2 with ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b, h2c⟩ <;> omega

theorem starEdge_castSucc_castSucc (v : Fin (N + 1)) (k : Fin N) :
    starEdge v.castSucc k.castSucc = embLeftEdge (starEdge v k) := by
  apply Edge.ext_iff'.mpr
  have h1 := starEdge_spec v.castSucc k.castSucc
  have h2 := starEdge_spec v k
  have hlo : (embLeftEdge (starEdge v k)).lo = (starEdge v k).lo := rfl
  have hhi : (embLeftEdge (starEdge v k)).hi = (starEdge v k).hi := rfl
  rw [hlo, hhi]
  simp only [Fin.val_castSucc] at h1
  rcases h1 with ⟨h1a, h1b, h1c⟩ | ⟨h1a, h1b, h1c⟩ <;>
    rcases h2 with ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b, h2c⟩ <;> omega

theorem starIndex_succ_embRightEdge (v : Fin (N + 1)) (e : Edge N) (h : Incident v e)
    (h' : Incident v.succ (embRightEdge e)) :
    starIndex v.succ (embRightEdge e) h' = (starIndex v e h).succ := by
  have heq : starEdge v.succ (starIndex v e h).succ = embRightEdge e := by
    rw [starEdge_succ_succ, starEdge_starIndex]
  have hidx := starIndex_starEdge v.succ (starIndex v e h).succ (heq ▸ h')
  simpa only [heq] using hidx

theorem starIndex_castSucc_embLeftEdge (v : Fin (N + 1)) (e : Edge N) (h : Incident v e)
    (h' : Incident v.castSucc (embLeftEdge e)) :
    starIndex v.castSucc (embLeftEdge e) h' = (starIndex v e h).castSucc := by
  have heq : starEdge v.castSucc (starIndex v e h).castSucc = embLeftEdge e := by
    rw [starEdge_castSucc_castSucc, starEdge_starIndex]
  have hidx := starIndex_starEdge v.castSucc (starIndex v e h).castSucc (heq ▸ h')
  simpa only [heq] using hidx

/-- Every edge of `K_{N+2}` not incident to `0` lies in the image of `embRightEdge`. -/
theorem exists_embRightEdge_of_not_incident_zero {e : Edge (N + 1)}
    (h : ¬ Incident (0 : Fin (N + 2)) e) : ∃ e₀ : Edge N, embRightEdge e₀ = e := by
  have hlo : 0 < e.lo := by
    simp only [Incident, Fin.val_zero, not_or] at h
    omega
  have hlt := e.lo_lt_hi
  have hhi := e.hi_le
  refine ⟨⟨(⟨e.lo - 1, by omega⟩, ⟨e.hi - 1, by omega⟩), by simp [Fin.lt_def]; omega⟩, ?_⟩
  apply Edge.ext_iff'.mpr
  change (e.lo - 1) + 1 = e.lo ∧ (e.hi - 1) + 1 = e.hi
  omega

/-- Every edge of `K_{N+2}` not incident to `Fin.last (N + 1)` lies in the image of `embLeftEdge`. -/
theorem exists_embLeftEdge_of_not_incident_last {e : Edge (N + 1)}
    (h : ¬ Incident (Fin.last (N + 1)) e) : ∃ e₀ : Edge N, embLeftEdge e₀ = e := by
  have hlt := e.lo_lt_hi
  have hhi := e.hi_le
  have hne : e.hi < N + 1 := by
    simp only [Incident, Fin.val_last, not_or] at h
    omega
  refine ⟨⟨(⟨e.lo, by omega⟩, ⟨e.hi, by omega⟩), by simp [Fin.lt_def]; omega⟩, ?_⟩
  apply Edge.ext_iff'.mpr
  exact ⟨rfl, rfl⟩

/-- Projection of an `(N + 1)`-simplex state onto the face opposite vertex `0`. -/
def projRight (π : X → Z) (x : State (N + 1) X) : State N Z :=
  fun e ↦ π (x (embRightEdge e))

/-- Projection of an `(N + 1)`-simplex state onto the face opposite vertex `N + 1`. -/
def projLeft (π : X → Z) (x : State (N + 1) X) : State N Z :=
  fun e ↦ π (x (embLeftEdge e))

/-- Slots `1, …, N` of `R` descend along `π` to the `N`-simplex local map `Y` on `domain`. -/
def DescendsRightN (R : (Fin (N + 1) → X) → Fin (N + 1) → X)
    (domain : (Fin (N + 1) → X) → Prop) (π : X → Z) (Y : (Fin N → Z) → Fin N → Z) : Prop :=
  ∀ q, domain q → ∀ k : Fin N, π (R q k.succ) = Y (fun j ↦ π (q j.succ)) k

/-- Slots `0, …, N - 1` of `R` descend along `π` to the `N`-simplex local map `Y` on `domain`. -/
def DescendsLeftN (R : (Fin (N + 1) → X) → Fin (N + 1) → X)
    (domain : (Fin (N + 1) → X) → Prop) (π : X → Z) (Y : (Fin N → Z) → Fin N → Z) : Prop :=
  ∀ q, domain q → ∀ k : Fin N, π (R q k.castSucc) = Y (fun j ↦ π (q j.castSucc)) k

theorem projRight_step_zero (R : (Fin (N + 1) → X) → Fin (N + 1) → X) (π : X → Z)
    (x : State (N + 1) X) :
    projRight π (step R 0 x) = projRight π x := by
  funext e
  simp only [projRight, step_of_not_incident R x (not_incident_zero_embRightEdge e)]

theorem projLeft_step_last (R : (Fin (N + 1) → X) → Fin (N + 1) → X) (π : X → Z)
    (x : State (N + 1) X) :
    projLeft π (step R (Fin.last (N + 1)) x) = projLeft π x := by
  funext e
  simp only [projLeft, step_of_not_incident R x (not_incident_last_embLeftEdge e)]

theorem projRight_step_succ {R : (Fin (N + 1) → X) → Fin (N + 1) → X}
    {domain : (Fin (N + 1) → X) → Prop} {π : X → Z} {Y : (Fin N → Z) → Fin N → Z}
    (hdesc : DescendsRightN R domain π Y) (v : Fin (N + 1)) {x : State (N + 1) X}
    (hx : domain (readStar v.succ x)) :
    projRight π (step R v.succ x) = step Y v (projRight π x) := by
  funext e
  simp only [projRight, step]
  by_cases hve : Incident v e
  · have hve' : Incident v.succ (embRightEdge e) := (incident_succ_embRightEdge_iff v e).mpr hve
    rw [dite_eq_left hve', dite_eq_left hve, starIndex_succ_embRightEdge v e hve hve',
      hdesc (readStar v.succ x) hx]
    congr 1
    funext j
    simp only [readStar, projRight, starEdge_succ_succ]
  · have hve' : ¬ Incident v.succ (embRightEdge e) :=
      fun hc ↦ hve ((incident_succ_embRightEdge_iff v e).mp hc)
    rw [dite_eq_right hve', dite_eq_right hve]

theorem projLeft_step_castSucc {R : (Fin (N + 1) → X) → Fin (N + 1) → X}
    {domain : (Fin (N + 1) → X) → Prop} {π : X → Z} {Y : (Fin N → Z) → Fin N → Z}
    (hdesc : DescendsLeftN R domain π Y) (v : Fin (N + 1)) {x : State (N + 1) X}
    (hx : domain (readStar v.castSucc x)) :
    projLeft π (step R v.castSucc x) = step Y v (projLeft π x) := by
  funext e
  simp only [projLeft, step]
  by_cases hve : Incident v e
  · have hve' : Incident v.castSucc (embLeftEdge e) :=
      (incident_castSucc_embLeftEdge_iff v e).mpr hve
    rw [dite_eq_left hve', dite_eq_left hve, starIndex_castSucc_embLeftEdge v e hve hve',
      hdesc (readStar v.castSucc x) hx]
    congr 1
    funext j
    simp only [readStar, projLeft, starEdge_castSucc_castSucc]
  · have hve' : ¬ Incident v.castSucc (embLeftEdge e) :=
      fun hc ↦ hve ((incident_castSucc_embLeftEdge_iff v e).mp hc)
    rw [dite_eq_right hve', dite_eq_right hve]

private theorem run_cons {m : ℕ} {α : Type*} (F : (Fin m → α) → Fin m → α) (v : Fin (m + 1))
    (vs : List (Fin (m + 1))) (x : State m α) :
    run F (v :: vs) x = run F vs (step F v x) := rfl

theorem projRight_run_map_succ {R : (Fin (N + 1) → X) → Fin (N + 1) → X}
    {domain : (Fin (N + 1) → X) → Prop} {π : X → Z} {Y : (Fin N → Z) → Fin N → Z}
    (hdesc : DescendsRightN R domain π Y) :
    ∀ (vs : List (Fin (N + 1))) (x : State (N + 1) X),
      RunDomain R domain (vs.map Fin.succ) x →
      projRight π (run R (vs.map Fin.succ) x) = run Y vs (projRight π x)
  | [], _, _ => rfl
  | v :: vs, x, ⟨hx, hrest⟩ => by
    rw [List.map_cons, run_cons, run_cons,
      projRight_run_map_succ hdesc vs (step R v.succ x) hrest,
      projRight_step_succ hdesc v hx]

theorem projLeft_run_map_castSucc {R : (Fin (N + 1) → X) → Fin (N + 1) → X}
    {domain : (Fin (N + 1) → X) → Prop} {π : X → Z} {Y : (Fin N → Z) → Fin N → Z}
    (hdesc : DescendsLeftN R domain π Y) :
    ∀ (vs : List (Fin (N + 1))) (x : State (N + 1) X),
      RunDomain R domain (vs.map Fin.castSucc) x →
      projLeft π (run R (vs.map Fin.castSucc) x) = run Y vs (projLeft π x)
  | [], _, _ => rfl
  | v :: vs, x, ⟨hx, hrest⟩ => by
    rw [List.map_cons, run_cons, run_cons,
      projLeft_run_map_castSucc hdesc vs (step R v.castSucc x) hrest,
      projLeft_step_castSucc hdesc v hx]

theorem run_append (R : (Fin (N + 1) → X) → Fin (N + 1) → X)
    (l₁ l₂ : List (Fin (N + 2))) (x : State (N + 1) X) :
    run R (l₁ ++ l₂) x = run R l₂ (run R l₁ x) :=
  List.foldl_append

theorem runDomain_append {R : (Fin (N + 1) → X) → Fin (N + 1) → X}
    {domain : (Fin (N + 1) → X) → Prop} :
    ∀ (l₁ l₂ : List (Fin (N + 2))) (x : State (N + 1) X),
      RunDomain R domain (l₁ ++ l₂) x ↔
        RunDomain R domain l₁ x ∧ RunDomain R domain l₂ (run R l₁ x)
  | [], l₂, x => by simp [RunDomain, run]
  | v :: l₁, l₂, x => by
    simp only [List.cons_append, RunDomain, run, List.foldl_cons, runDomain_append l₁ l₂, and_assoc]

theorem finRange_succ_eq_cons (m : ℕ) :
    List.finRange (m + 1) = (0 : Fin (m + 1)) :: (List.finRange m).map Fin.succ := by
  exact List.finRange_succ

theorem finRange_succ_eq_append (m : ℕ) :
    List.finRange (m + 1) = (List.finRange m).map Fin.castSucc ++ [Fin.last m] := by
  exact List.finRange_succ_last

/-- **Right path transport (left path):** under `DescendsRightN`, `projRight π (leftPath R x)`
equals `leftPath Y (projRight π x)`. -/
theorem leftPath_projRight {R : (Fin (N + 1) → X) → Fin (N + 1) → X}
    {domain : (Fin (N + 1) → X) → Prop} {π : X → Z} {Y : (Fin N → Z) → Fin N → Z}
    (hdesc : DescendsRightN R domain π Y) {x : State (N + 1) X}
    (hx : PathsDomain R domain x) :
    projRight π (leftPath R x) = leftPath Y (projRight π x) := by
  have hL := hx.1
  rw [finRange_succ_eq_cons (N + 1)] at hL
  rw [leftPath, finRange_succ_eq_cons (N + 1), run_cons,
    projRight_run_map_succ hdesc (List.finRange (N + 1)) (step R 0 x) hL.2,
    projRight_step_zero]
  rfl

/-- **Right path transport (right path):** under `DescendsRightN`, `projRight π (rightPath R x)`
equals `rightPath Y (projRight π x)`. -/
theorem rightPath_projRight {R : (Fin (N + 1) → X) → Fin (N + 1) → X}
    {domain : (Fin (N + 1) → X) → Prop} {π : X → Z} {Y : (Fin N → Z) → Fin N → Z}
    (hdesc : DescendsRightN R domain π Y) {x : State (N + 1) X}
    (hx : PathsDomain R domain x) :
    projRight π (rightPath R x) = rightPath Y (projRight π x) := by
  have hrev : (List.finRange (N + 2)).reverse =
      (List.finRange (N + 1)).reverse.map Fin.succ ++ [0] := by
    rw [finRange_succ_eq_cons (N + 1), List.reverse_cons, List.map_reverse]
  have hR := hx.2
  rw [hrev, runDomain_append] at hR
  simp only [rightPath, hrev, run_append]
  change projRight π (step R 0 (run R ((List.finRange (N + 1)).reverse.map Fin.succ) x)) = _
  rw [projRight_step_zero, projRight_run_map_succ hdesc _ x hR.1]

/-- **Left path transport (left path):** under `DescendsLeftN`, `projLeft π (leftPath R x)`
equals `leftPath Y (projLeft π x)`. -/
theorem leftPath_projLeft {R : (Fin (N + 1) → X) → Fin (N + 1) → X}
    {domain : (Fin (N + 1) → X) → Prop} {π : X → Z} {Y : (Fin N → Z) → Fin N → Z}
    (hdesc : DescendsLeftN R domain π Y) {x : State (N + 1) X}
    (hx : PathsDomain R domain x) :
    projLeft π (leftPath R x) = leftPath Y (projLeft π x) := by
  have hL := hx.1
  rw [finRange_succ_eq_append (N + 1), runDomain_append] at hL
  simp only [leftPath, finRange_succ_eq_append (N + 1), run_append]
  change projLeft π (step R (Fin.last (N + 1)) (run R ((List.finRange (N + 1)).map Fin.castSucc) x)) = _
  rw [projLeft_step_last, projLeft_run_map_castSucc hdesc _ x hL.1]

/-- **Left path transport (right path):** under `DescendsLeftN`, `projLeft π (rightPath R x)`
equals `rightPath Y (projLeft π x)`. -/
theorem rightPath_projLeft {R : (Fin (N + 1) → X) → Fin (N + 1) → X}
    {domain : (Fin (N + 1) → X) → Prop} {π : X → Z} {Y : (Fin N → Z) → Fin N → Z}
    (hdesc : DescendsLeftN R domain π Y) {x : State (N + 1) X}
    (hx : PathsDomain R domain x) :
    projLeft π (rightPath R x) = rightPath Y (projLeft π x) := by
  have hrev : (List.finRange (N + 2)).reverse =
      Fin.last (N + 1) :: (List.finRange (N + 1)).reverse.map Fin.castSucc := by
    rw [finRange_succ_eq_append (N + 1), List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_reverse]
  have hR := hx.2
  rw [hrev] at hR
  rw [rightPath, hrev, run_cons,
    projLeft_run_map_castSucc hdesc _ (step R (Fin.last (N + 1)) x) hR.2,
    projLeft_step_last]
  rfl

end TransportN

/-! ### Fibre rigidity, partial torus peeling, and star-product invariance -/

section PeelingN

variable {N : ℕ} {K X Z : Type*} [Field K]

/-- Fibre left-rigidity at edge `e` and label `x` along `π`: a left diagonal gauge move supported
on the block of `e` that preserves `π` must be trivial. -/
def FibreLeftRigidAtN (A : Edge (N + 1) → X → Matrix (Tri (N + 1)) (Tri (N + 1)) K)
    (π : X → Z) (e : Edge (N + 1)) (x : X) : Prop :=
  ∀ (y : X) (d : Tri (N + 1) → Kˣ), (∀ t, ¬ Contains e t → d t = 1) →
    π y = π x → A e y = dgU d * A e x → ∀ t, d t = 1

/-- Fibre right-rigidity at edge `e` and label `x` along `π`: a right diagonal gauge move supported
on the block of `e` that preserves `π` must be trivial. -/
def FibreRightRigidAtN (A : Edge (N + 1) → X → Matrix (Tri (N + 1)) (Tri (N + 1)) K)
    (π : X → Z) (e : Edge (N + 1)) (x : X) : Prop :=
  ∀ (y : X) (d : Tri (N + 1) → Kˣ), (∀ t, ¬ Contains e t → d t = 1) →
    π y = π x → A e y = A e x * dgU d → ∀ t, d t = 1

/-- **Partial reverse-lexicographic peeling (right descent):** fixing `π` and assuming fibre
left-rigidity on all edges not incident to vertex `0` kills every `(g t).2`, every `(g t).1` on
triangles with `t.1.1 ≠ 0`, and both `lmul g e` and `rmul g e` on every edge not incident to `0`. -/
theorem peel_right_of_fibreLeftRigidAtN
    {A : Edge (N + 1) → X → Matrix (Tri (N + 1)) (Tri (N + 1)) K} {π : X → Z}
    {x y : State (N + 1) X} {g : TGauge (N + 1) K}
    (hg : blockLabels A y = tact g (blockLabels A x))
    (hπ : ∀ e : Edge (N + 1), ¬ Incident (0 : Fin (N + 2)) e → π (y e) = π (x e))
    (hrig : ∀ e : Edge (N + 1), ¬ Incident (0 : Fin (N + 2)) e → FibreLeftRigidAtN A π e (x e)) :
    (∀ t : Tri (N + 1), (g t).2 = 1) ∧
    (∀ t : Tri (N + 1), t.1.1 ≠ 0 → (g t).1 = 1) ∧
    (∀ e : Edge (N + 1), ¬ Incident (0 : Fin (N + 2)) e → lmul g e = 1 ∧ rmul g e = 1) := by
  have Q : ∀ n, ∀ e : Edge (N + 1), (N + 1 + 1) * (N + 1 + 1) - key e = n →
      ¬ Incident (0 : Fin (N + 2)) e →
      ∀ t : Tri (N + 1), (e = t.ac → (g t).1 = 1) ∧ (e = t.bc → (g t).2 = 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro e hn he0
      have hb := key_lt_bound e
      have hlo : 0 < e.lo := by
        simp only [Incident, Fin.val_zero, not_or] at he0; omega
      have hr : rmul g e = 1 := by
        funext t
        simp only [rmul, Pi.one_apply]
        split_ifs with h1 h2
        · have hk := key_lt (h1 ▸ t.lexLt_ab_ac)
          have hb' := key_lt_bound t.ac
          have h0ac : ¬ Incident (0 : Fin (N + 2)) t.ac := by
            have h1lo : e.lo = t.1.1.val := by rw [h1]; rfl
            have hlt := t.ac.lo_lt_hi
            simp only [Incident, Fin.val_zero, Tri.ac, Edge.lo, Edge.hi, not_or]
            omega
          exact (ih _ (by omega) t.ac rfl h0ac t).1 rfl
        · have hk := key_lt (h2 ▸ t.lexLt_ac_bc)
          have hb' := key_lt_bound t.bc
          have h0bc : ¬ Incident (0 : Fin (N + 2)) t.bc := by
            have hlt1 := t.lt₁
            have hlt2 := t.lt₂
            simp only [Incident, Fin.val_zero, Tri.bc, Edge.lo, Edge.hi, not_or]
            omega
          exact (ih _ (by omega) t.bc rfl h0bc t).2 rfl
        · rfl
      have he := congrFun hg e
      simp only [blockLabels, tact, hr, dgU_one, mul_one] at he
      have hl := hrig e he0 (y e) (lmul g e) (fun t ht ↦ lmul_of_not ht) (hπ e he0) he
      intro t
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have := hl t
        simpa [lmul, h] using this
      · have := hl t
        simpa [lmul, h, t.ac_ne_bc.symm] using this
  have h2 : ∀ t : Tri (N + 1), (g t).2 = 1 := by
    intro t
    have h0bc : ¬ Incident (0 : Fin (N + 2)) t.bc := by
      have hlt1 := t.lt₁; have hlt2 := t.lt₂
      simp only [Incident, Fin.val_zero, Tri.bc, Edge.lo, Edge.hi, not_or]; omega
    exact (Q _ t.bc rfl h0bc t).2 rfl
  have h1 : ∀ t : Tri (N + 1), t.1.1 ≠ 0 → (g t).1 = 1 := by
    intro t ht
    have h0ac : ¬ Incident (0 : Fin (N + 2)) t.ac := by
      have hne : t.1.1.val ≠ 0 := fun h ↦ ht (Fin.ext h)
      have hlt := t.ac.lo_lt_hi
      simp only [Incident, Fin.val_zero, Tri.ac, Edge.lo, Edge.hi, not_or]; omega
    exact (Q _ t.ac rfl h0ac t).1 rfl
  refine ⟨h2, h1, fun e he0 ↦ ⟨?_, ?_⟩⟩
  · funext t
    simp only [lmul, Pi.one_apply]
    split_ifs with ha hb
    · have ht0 : t.1.1 ≠ 0 := by
        intro hz
        apply he0
        left; rw [ha]; simp [Tri.ac, Edge.lo, hz]
      rw [h1 t ht0, inv_one]
    · rw [h2 t, inv_one]
    · rfl
  · funext t
    simp only [rmul, Pi.one_apply]
    split_ifs with ha hb
    · have ht0 : t.1.1 ≠ 0 := by
        intro hz
        apply he0
        left; rw [ha]; simp [Tri.ab, Edge.lo, hz]
      exact h1 t ht0
    · exact h2 t
    · rfl

/-- **Partial lexicographic peeling (left descent):** fixing `π` and assuming fibre right-rigidity
on all edges not incident to `Fin.last (N + 1)` kills every `(g t).1`, every `(g t).2` on triangles
with `t.1.2.2 ≠ Fin.last (N + 1)`, and both `lmul g e` and `rmul g e` on every edge not incident to
`Fin.last (N + 1)`. -/
theorem peel_left_of_fibreRightRigidAtN
    {A : Edge (N + 1) → X → Matrix (Tri (N + 1)) (Tri (N + 1)) K} {π : X → Z}
    {x y : State (N + 1) X} {g : TGauge (N + 1) K}
    (hg : blockLabels A y = tact g (blockLabels A x))
    (hπ : ∀ e : Edge (N + 1), ¬ Incident (Fin.last (N + 1)) e → π (y e) = π (x e))
    (hrig : ∀ e : Edge (N + 1), ¬ Incident (Fin.last (N + 1)) e → FibreRightRigidAtN A π e (x e)) :
    (∀ t : Tri (N + 1), (g t).1 = 1) ∧
    (∀ t : Tri (N + 1), t.1.2.2 ≠ Fin.last (N + 1) → (g t).2 = 1) ∧
    (∀ e : Edge (N + 1), ¬ Incident (Fin.last (N + 1)) e → lmul g e = 1 ∧ rmul g e = 1) := by
  have P : ∀ n, ∀ e : Edge (N + 1), key e = n →
      ¬ Incident (Fin.last (N + 1)) e →
      ∀ t : Tri (N + 1), (e = t.ab → (g t).1 = 1) ∧ (e = t.ac → (g t).2 = 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro e hn heN
      have hhi : e.hi < N + 1 := by
        have := e.hi_le
        simp only [Incident, Fin.val_last, not_or] at heN; omega
      have hl : lmul g e = 1 := by
        funext t
        simp only [lmul, Pi.one_apply]
        split_ifs with h1 h2
        · have hk := key_lt (h1 ▸ t.lexLt_ab_ac)
          have hNab : ¬ Incident (Fin.last (N + 1)) t.ab := by
            have hlt1 := t.lt₁; have hlt2 := t.lt₂; have hle := t.1.2.2.isLt
            simp only [Incident, Fin.val_last, Tri.ab, Edge.lo, Edge.hi, not_or]; omega
          rw [(ih _ (hn ▸ hk) t.ab rfl hNab t).1 rfl, inv_one]
        · have hk := key_lt (h2 ▸ t.lexLt_ac_bc)
          have hNac : ¬ Incident (Fin.last (N + 1)) t.ac := by
            have h2hi : e.hi = t.1.2.2.val := by rw [h2]; rfl
            have hlt1 := t.lt₁; have hlt2 := t.lt₂
            simp only [Incident, Fin.val_last, Tri.ac, Edge.lo, Edge.hi, not_or]; omega
          rw [(ih _ (hn ▸ hk) t.ac rfl hNac t).2 rfl, inv_one]
        · rfl
      have he := congrFun hg e
      simp only [blockLabels, tact, hl, dgU_one, one_mul] at he
      have hr := hrig e heN (y e) (rmul g e) (fun t ht ↦ rmul_of_not ht) (hπ e heN) he
      intro t
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have := hr t
        simpa [rmul, h] using this
      · have := hr t
        simpa [rmul, h, t.ab_ne_ac.symm] using this
  have h1 : ∀ t : Tri (N + 1), (g t).1 = 1 := by
    intro t
    have hNab : ¬ Incident (Fin.last (N + 1)) t.ab := by
      have hlt1 := t.lt₁; have hlt2 := t.lt₂; have hle := t.1.2.2.isLt
      simp only [Incident, Fin.val_last, Tri.ab, Edge.lo, Edge.hi, not_or]; omega
    exact (P _ t.ab rfl hNab t).1 rfl
  have h2 : ∀ t : Tri (N + 1), t.1.2.2 ≠ Fin.last (N + 1) → (g t).2 = 1 := by
    intro t ht
    have hNac : ¬ Incident (Fin.last (N + 1)) t.ac := by
      have hne : t.1.2.2.val ≠ N + 1 := fun h ↦ ht (Fin.ext h)
      have hlt := t.ac.lo_lt_hi
      have hle := t.1.2.2.isLt
      simp only [Incident, Fin.val_last, Tri.ac, Edge.lo, Edge.hi, not_or]; omega
    exact (P _ t.ac rfl hNac t).2 rfl
  refine ⟨h1, h2, fun e heN ↦ ⟨?_, ?_⟩⟩
  · funext t
    simp only [lmul, Pi.one_apply]
    split_ifs with ha hb
    · rw [h1 t, inv_one]
    · have htN : t.1.2.2 ≠ Fin.last (N + 1) := by
        intro hlast
        apply heN
        right; rw [hb]; simp [Tri.bc, Edge.hi, hlast]
      rw [h2 t htN, inv_one]
    · rfl
  · funext t
    simp only [rmul, Pi.one_apply]
    split_ifs with ha hb
    · exact h1 t
    · have htN : t.1.2.2 ≠ Fin.last (N + 1) := by
        intro hlast
        apply heN
        right; rw [hb]; simp [Tri.ac, Edge.hi, hlast]
      exact h2 t htN
    · rfl

/-! ### Star-product invariance for surviving single-star gauge scalars -/

/-- `starList 0` is a prefix of `allEdges (N + 1)` (the edges with `e.lo = 0`). -/
theorem allEdges_eq_starList_zero_append :
    allEdges (N + 1) = starList (0 : Fin (N + 2)) ++ edgesFrom (N + 1) 1 := by
  have hsplit : allEdges (N + 1) =
      (allEdges (N + 1)).filter (fun e ↦ decide (e.lo = 0)) ++ edgesFrom (N + 1) 1 := by
    unfold edgesFrom
    have := filter_split (fun _ : Edge (N + 1) ↦ true) (fun e ↦ decide (e.lo = 0))
      (fun e ↦ decide (1 ≤ e.lo)) (allEdges (N + 1))
      (fun e _ ↦ Eq.symm (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega))
      (fun e _ h ↦ by simp only [decide_eq_true_eq] at h; omega)
      (allEdges_pairwise.imp fun {a b} hab ha ↦ by
        simp only [decide_eq_true_eq, decide_eq_false_iff_not] at ha ⊢
        unfold LexLt at hab; omega)
    simpa only [List.filter_true] using this
  rw [hsplit]
  congr 1
  have hperm : ((allEdges (N + 1)).filter fun e ↦ decide (e.lo = 0)).Perm
      (starList (0 : Fin (N + 2))) := by
    refine (List.perm_ext_iff_of_nodup (allEdges_nodup.filter _)
      ((starList_pairwise (0 : Fin (N + 2))).imp fun h heq ↦ by
        subst heq; exact lexLt_irrefl _ h)).2 fun e ↦ ?_
    simp only [List.mem_filter, mem_allEdges, true_and, decide_eq_true_eq, mem_starList, Incident,
      Fin.val_zero]
    have := e.lo_lt_hi
    omega
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ (lexLt_asymm h1 h2).elim)
    (allEdges_pairwise.filter _) (starList_pairwise 0)

/-- When `(g t).2 = 1` for every triangle `t`, `tact g` preserves the star product at vertex `0`. -/
theorem star0_prod_tact (g : TGauge (N + 1) K) (h2 : ∀ t : Tri (N + 1), (g t).2 = 1)
    (P : Edge (N + 1) → Matrix (Tri (N + 1)) (Tri (N + 1)) K) (hP : ∀ e, Supported e (P e)) :
    ((starList (0 : Fin (N + 2))).map fun e ↦ tact g P e).prod =
      ((starList (0 : Fin (N + 2))).map P).prod := by
  have hpref := prod_sandwich_prefix g P hP (starList (0 : Fin (N + 2))) (edgesFrom (N + 1) 1)
    allEdges_eq_starList_zero_append
  have hcum : cum g (starList (0 : Fin (N + 2))) = 1 := by
    funext t
    simp only [cum, Pi.one_apply]
    split_ifs with hbc hac hab
    · rfl
    · exact h2 t
    · exfalso
      apply hac
      rw [mem_starList] at hab ⊢
      have hlt1 := t.lt₁; have hlt2 := t.lt₂
      simp only [Incident, Fin.val_zero, Tri.ab, Tri.ac, Edge.lo, Edge.hi] at hab ⊢
      omega
    · rfl
  simpa only [tact, hcum, dgU_one, mul_one] using hpref

/-- Running diagonal along a prefix of `starList (Fin.last (N + 1))` when `(g t).1 = 1` everywhere. -/
private def starLastCum (g : TGauge (N + 1) K) (p : List (Edge (N + 1))) (t : Tri (N + 1)) : Kˣ :=
  if t.bc ∈ p then 1 else if t.ac ∈ p then (g t).2 else 1

private theorem mem_starLast_iff_lexLt {p q : List (Edge (N + 1))} {e : Edge (N + 1)}
    (h : starList (Fin.last (N + 1)) = p ++ e :: q) {f : Edge (N + 1)}
    (hf : Incident (Fin.last (N + 1)) f) : f ∈ p ↔ LexLt f e := by
  have hp := starList_pairwise (Fin.last (N + 1))
  rw [h, List.pairwise_append] at hp
  obtain ⟨-, hq, hpq⟩ := hp
  constructor
  · exact fun hfp ↦ hpq f hfp e List.mem_cons_self
  · intro hfe
    have hfm : f ∈ starList (Fin.last (N + 1)) := mem_starList.mpr hf
    rw [h] at hfm
    rcases List.mem_append.1 hfm with hfp | hfm
    · exact hfp
    · rcases List.mem_cons.1 hfm with rfl | hfq
      · exact absurd hfe (lexLt_irrefl _)
      · exact absurd hfe (lexLt_asymm ((List.pairwise_cons.1 hq).1 f hfq))

private theorem starLastCum_step (g : TGauge (N + 1) K) (h1 : ∀ t, (g t).1 = 1)
    {p q : List (Edge (N + 1))} {e : Edge (N + 1)}
    (h : starList (Fin.last (N + 1)) = p ++ e :: q) (t : Tri (N + 1)) :
    (Contains e t → starLastCum g p t * lmul g e t = 1) ∧
      starLastCum g p t * lmul g e t * rmul g e t = starLastCum g (p ++ [e]) t := by
  have he_inc : Incident (Fin.last (N + 1)) e := by
    rw [← mem_starList, h]; simp
  have he_not_ab : e ≠ t.ab := by
    intro hab
    have hlt1 := t.lt₁; have hlt2 := t.lt₂; have hle := t.1.2.2.isLt
    simp only [Incident, Fin.val_last, hab, Tri.ab, Edge.lo, Edge.hi] at he_inc
    omega
  by_cases he : Contains e t
  · rcases he with rfl | rfl | rfl
    · exact (he_not_ab rfl).elim
    · have hbc_inc : Incident (Fin.last (N + 1)) t.bc := by
        have hlt1 := t.lt₁; have hlt2 := t.lt₂
        simp only [Incident, Fin.val_last, Tri.ac, Tri.bc, Edge.lo, Edge.hi] at he_inc ⊢
        omega
      have hbc_not : t.bc ∉ p := by
        rw [mem_starLast_iff_lexLt h hbc_inc]
        exact lexLt_asymm t.lexLt_ac_bc
      have hac_not : t.ac ∉ p := by
        rw [mem_starLast_iff_lexLt h he_inc]
        exact lexLt_irrefl _
      simp [starLastCum, lmul, rmul, h1, hbc_not, hac_not, t.ab_ne_ac.symm, t.ac_ne_bc.symm]
    · have hac_inc : Incident (Fin.last (N + 1)) t.ac := by
        have hlt1 := t.lt₁; have hlt2 := t.lt₂
        simp only [Incident, Fin.val_last, Tri.ac, Tri.bc, Edge.lo, Edge.hi] at he_inc ⊢
        omega
      have hbc_not : t.bc ∉ p := by
        rw [mem_starLast_iff_lexLt h he_inc]
        exact lexLt_irrefl _
      have hac_in : t.ac ∈ p := (mem_starLast_iff_lexLt h hac_inc).mpr t.lexLt_ac_bc
      simp [starLastCum, lmul, rmul, hbc_not, hac_in, t.ab_ne_bc.symm, t.ac_ne_bc.symm]
  · refine ⟨fun h' ↦ absurd h' he, ?_⟩
    simp only [Contains, not_or] at he
    rw [lmul_of_not (by simp [Contains, he]), rmul_of_not (by simp [Contains, he])]
    simp [starLastCum, Ne.symm he.2.1, Ne.symm he.2.2]

private theorem starLast_prod_tact_prefix (g : TGauge (N + 1) K) (h1 : ∀ t, (g t).1 = 1)
    (P : Edge (N + 1) → Matrix (Tri (N + 1)) (Tri (N + 1)) K) (hP : ∀ e, Supported e (P e))
    (p : List (Edge (N + 1))) :
    ∀ q, starList (Fin.last (N + 1)) = p ++ q →
      (p.map fun e ↦ tact g P e).prod = (p.map P).prod * dgU (starLastCum g p) := by
  induction p using List.reverseRecOn with
  | nil =>
    intro _ _
    have : starLastCum g ([] : List (Edge (N + 1))) = 1 := funext fun t ↦ by simp [starLastCum]
    simp [this, dgU_one]
  | append_singleton p e ih =>
    intro q hq
    have hq' : starList (Fin.last (N + 1)) = p ++ e :: q := by simpa using hq
    rw [List.map_append, List.prod_append, ih (e :: q) (by simpa using hq), List.map_append,
      List.prod_append]
    have hstep := starLastCum_step g h1 hq'
    have hc : dgU (starLastCum g p) * dgU (lmul g e) * P e =
        P e * (dgU (starLastCum g p) * dgU (lmul g e)) := by
      rw [dgU_mul_dgU]
      exact dgU_comm (hP e) fun t ht ↦ (hstep t).1 ht
    have hf : starLastCum g p * lmul g e * rmul g e = starLastCum g (p ++ [e]) :=
      funext fun t ↦ (hstep t).2
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, tact]
    calc (p.map P).prod * dgU (starLastCum g p) * (dgU (lmul g e) * P e * dgU (rmul g e))
        = (p.map P).prod * (dgU (starLastCum g p) * dgU (lmul g e) * P e) * dgU (rmul g e) := by
          simp only [mul_assoc]
      _ = (p.map P).prod * P e * dgU (starLastCum g (p ++ [e])) := by
          rw [hc, ← hf, ← dgU_mul_dgU, ← dgU_mul_dgU]
          simp only [mul_assoc]

/-- When `(g t).1 = 1` for every triangle `t`, `tact g` preserves the star product at vertex
`Fin.last (N + 1)`. -/
theorem starLast_prod_tact (g : TGauge (N + 1) K) (h1 : ∀ t : Tri (N + 1), (g t).1 = 1)
    (P : Edge (N + 1) → Matrix (Tri (N + 1)) (Tri (N + 1)) K) (hP : ∀ e, Supported e (P e)) :
    ((starList (Fin.last (N + 1))).map fun e ↦ tact g P e).prod =
      ((starList (Fin.last (N + 1))).map P).prod := by
  rw [starLast_prod_tact_prefix g h1 P hP (starList (Fin.last (N + 1))) [] (by simp)]
  have hcum : starLastCum g (starList (Fin.last (N + 1))) = 1 := by
    funext t
    simp only [starLastCum, Pi.one_apply]
    split_ifs with hbc hac
    · rfl
    · exfalso
      apply hbc
      rw [mem_starList] at hac ⊢
      have hlt1 := t.lt₁; have hlt2 := t.lt₂
      simp only [Incident, Fin.val_last, Tri.ac, Tri.bc, Edge.lo, Edge.hi] at hac ⊢
      omega
    · rfl
  rw [hcum, dgU_one, mul_one]

end PeelingN

/-! ### Local output uniqueness on a domain and main arbitrary-`N` subquotient criteria -/

section MainCriteriaN

variable {N : ℕ} {K X Z : Type*} [Field K]

/-- Domain-restricted local iff at every vertex star of `K_{N+2}`. -/
def LocalIffOn (L : Edge (N + 1) → X → Matrix (Tri (N + 1)) (Tri (N + 1)) K)
    (R : (Fin (N + 1) → X) → Fin (N + 1) → X) (domain : (Fin (N + 1) → X) → Prop) : Prop :=
  ∀ (v : Fin (N + 1 + 1)) (q : Fin (N + 1) → X), domain q →
    ∀ q' : Fin (N + 1) → X,
      (List.ofFn fun k ↦ L (starEdge v k) (q k)).reverse.prod =
        (List.ofFn fun k ↦ L (starEdge v k) (q' k)).prod ↔ q' = R q

theorem LocalIffOn.refactorizes {L : Edge (N + 1) → X → Matrix (Tri (N + 1)) (Tri (N + 1)) K}
    {R : (Fin (N + 1) → X) → Fin (N + 1) → X} {domain : (Fin (N + 1) → X) → Prop}
    (h : LocalIffOn L R domain) : Refactorizes L R domain :=
  fun v q hq ↦ (h v q hq (R q)).mpr rfl

theorem LocalIff.localIffOn {L : Edge (N + 1) → X → Matrix (Tri (N + 1)) (Tri (N + 1)) K}
    {R : (Fin (N + 1) → X) → Fin (N + 1) → X} (h : LocalIff L R) :
    LocalIffOn L R (fun _ ↦ True) :=
  fun v q _ q' ↦ h v q q'

/-- `y` is written on edge `e` by an actual domain-regular local call along `vs`. -/
private theorem eq_of_factor_eq_run {L : Edge (N + 1) → X → Matrix (Tri (N + 1)) (Tri (N + 1)) K}
    {R : (Fin (N + 1) → X) → Fin (N + 1) → X} {domain : (Fin (N + 1) → X) → Prop}
    (hloc : LocalIffOn L R domain) {e : Edge (N + 1)} :
    ∀ (vs : List (Fin (N + 2))) (x : State (N + 1) X),
      RunDomain R domain vs x → (∃ v ∈ vs, Incident v e) →
      ∀ z : X, L e (run R vs x e) = L e z → run R vs x e = z
  | [], _, _, ⟨_, hv, _⟩, _, _ => absurd hv List.not_mem_nil
  | v :: vs, x, ⟨hx, hrest⟩, h, z, hz => by
    change run R vs (step R v x) e = z
    by_cases hvs : ∃ u ∈ vs, Incident u e
    · exact eq_of_factor_eq_run hloc vs (step R v x) hrest hvs z hz
    · push Not at hvs
      have hrun : run R vs (step R v x) e = step R v x e :=
        run_of_not_incident R vs (step R v x) hvs
      rw [run_cons, hrun] at hz
      rw [hrun]
      have hv : Incident v e := by
        obtain ⟨u, hu, hue⟩ := h
        rcases List.mem_cons.1 hu with rfl | hu
        · exact hue
        · exact absurd hue (hvs u hu)
      let k := starIndex v e hv
      have hk : starEdge v k = e := starEdge_starIndex v e hv
      have hstep : step R v x e = R (readStar v x) k := by
        conv_lhs => rw [← hk]
        exact step_starEdge R v x k
      rw [hstep] at hz ⊢
      have hl : (List.ofFn fun j ↦ L (starEdge v j) (readStar v x j)).reverse.prod =
          (List.ofFn fun j ↦ L (starEdge v j) (Function.update (R (readStar v x)) k z j)).prod := by
        rw [(hloc v (readStar v x) hx (R (readStar v x))).2 rfl]
        congr 1
        refine List.ofFn_inj.2 (funext fun j ↦ ?_)
        by_cases hj : j = k
        · subst hj
          rw [Function.update_self, hk, hz]
        · rw [Function.update_of_ne hj]
      have hupd := congrFun ((hloc v (readStar v x) hx _).1 hl) k
      rw [Function.update_self] at hupd
      exact hupd.symm

/-- **One-state arbitrary-`N` subquotient theorem (right descent / face opposite vertex `0`):**
if the `π`-projections on all edges not incident to `0` agree at the two endpoints and the family
is fibre-left-rigid at `leftPath R x e` on those edges, then `leftPath R x = rightPath R x`. -/
theorem paths_eq_of_projRight_eq_of_fibreLeftRigidAtN
    (A : Edge (N + 1) → X → Matrix (Tri (N + 1)) (Tri (N + 1)) K)
    (R : (Fin (N + 1) → X) → Fin (N + 1) → X) (domain : (Fin (N + 1) → X) → Prop)
    (π : X → Z)
    (hA : ∀ e a, Supported e (A e a) ∧ (A e a).det ≠ 0)
    (hloc : LocalIffOn (factorOf blockProj A) R domain)
    (x : State (N + 1) X) (hx : PathsDomain R domain x)
    (hΩ : OmegaN (blockLabels A (leftPath R x)))
    (hproj : projRight π (leftPath R x) = projRight π (rightPath R x))
    (hrig : ∀ e : Edge (N + 1), ¬ Incident (0 : Fin (N + 2)) e →
      FibreLeftRigidAtN A π e (leftPath R x e)) :
    leftPath R x = rightPath R x := by
  obtain ⟨g, hg⟩ := endpoints_torus hA hloc.refactorizes x hx hΩ
  have hπ : ∀ e : Edge (N + 1), ¬ Incident (0 : Fin (N + 2)) e →
      π (rightPath R x e) = π (leftPath R x e) := by
    intro e he0
    obtain ⟨e₀, rfl⟩ := exists_embRightEdge_of_not_incident_zero he0
    exact (congrFun hproj e₀).symm
  obtain ⟨hg2, _, hface⟩ := peel_right_of_fibreLeftRigidAtN hg hπ hrig
  -- 1. Edges not incident to vertex 0: equal matrices, hence equal labels by local uniqueness.
  have hnot0 : ∀ e : Edge (N + 1), ¬ Incident (0 : Fin (N + 2)) e →
      leftPath R x e = rightPath R x e := by
    intro e he0
    obtain ⟨hl, hr⟩ := hface e he0
    have hmat : A e (leftPath R x e) = A e (rightPath R x e) := by
      have he := congrFun hg e
      simp only [blockLabels, tact, hl, hr, dgU_one, one_mul, mul_one] at he
      exact he.symm
    exact eq_of_factor_eq_run hloc (List.finRange (N + 2)) x hx.1
      ⟨e.1.1, List.mem_finRange _, Or.inl rfl⟩ (rightPath R x e)
      (by change blockProj e (A e (leftPath R x e)) = _; rw [hmat]; rfl)
  -- 2. Star of vertex 0: the remaining gauge scalars preserve the star product at 0;
  --    local uniqueness at the last step of `rightPath` (vertex 0) recovers the star of 0.
  have hrev : (List.finRange (N + 2)).reverse =
      (List.finRange (N + 1)).reverse.map Fin.succ ++ [0] := by
    rw [finRange_succ_eq_cons (N + 1), List.reverse_cons, List.map_reverse]
  have hRdom := hx.2
  rw [hrev, runDomain_append] at hRdom
  set yR := run R ((List.finRange (N + 1)).reverse.map Fin.succ) x
  have hdom0 : domain (readStar (0 : Fin (N + 2)) yR) := hRdom.2.1
  have hright_eq : rightPath R x = step R 0 yR := by
    rw [rightPath, hrev, run_append]
    rfl
  have hstarR : readStar (0 : Fin (N + 2)) (rightPath R x) = R (readStar 0 yR) := by
    funext k
    rw [hright_eq]
    exact step_starEdge R 0 yR k
  have hprod_eq :
      (List.ofFn fun k ↦ factorOf blockProj A (starEdge 0 k) (readStar 0 (rightPath R x) k)).prod =
      (List.ofFn fun k ↦ factorOf blockProj A (starEdge 0 k) (readStar 0 (leftPath R x) k)).prod := by
    have hmap : ∀ z : State (N + 1) X,
        (List.ofFn fun k ↦ factorOf blockProj A (starEdge (0 : Fin (N + 2)) k) (readStar 0 z k)) =
        (starList (0 : Fin (N + 2))).map (fun e ↦ blockLabels A z e) := by
      intro z
      simp only [starList, List.map_ofFn, Function.comp_def, factorOf, readStar, blockLabels]
      congr 1
      funext k
      exact blockProj_of_supported (hA _ _).1
    rw [hmap (rightPath R x), hmap (leftPath R x), hg]
    exact star0_prod_tact g hg2 (blockLabels A (leftPath R x)) (fun e ↦ (hA e _).1)
  have hlocL : (List.ofFn fun k ↦ factorOf blockProj A (starEdge 0 k) (readStar 0 yR k)).reverse.prod =
      (List.ofFn fun k ↦ factorOf blockProj A (starEdge 0 k) (readStar 0 (leftPath R x) k)).prod := by
    rw [← hprod_eq, hstarR]
    exact (hloc 0 (readStar 0 yR) hdom0 (R (readStar 0 yR))).mpr rfl
  have hstar0 : readStar (0 : Fin (N + 2)) (leftPath R x) = readStar 0 (rightPath R x) := by
    rw [hstarR]
    exact (hloc 0 (readStar 0 yR) hdom0 _).mp hlocL
  funext e
  by_cases he0 : Incident (0 : Fin (N + 2)) e
  · have h := congrFun hstar0 (starIndex 0 e he0)
    simpa only [readStar, starEdge_starIndex] using h
  · exact hnot0 e he0

/-- **Pointwise arbitrary-`N` subquotient criterion (right descent, slots `1, …, N` → `Y`).** -/
theorem paths_eq_of_subquotient_right
    (A : Edge (N + 1) → X → Matrix (Tri (N + 1)) (Tri (N + 1)) K)
    (R : (Fin (N + 1) → X) → Fin (N + 1) → X) (domain : (Fin (N + 1) → X) → Prop)
    (π : X → Z) (Y : (Fin N → Z) → Fin N → Z)
    (hA : ∀ e a, Supported e (A e a) ∧ (A e a).det ≠ 0)
    (hloc : LocalIffOn (factorOf blockProj A) R domain)
    (hdesc : DescendsRightN R domain π Y)
    (x : State (N + 1) X) (hx : PathsDomain R domain x)
    (hΩ : OmegaN (blockLabels A (leftPath R x)))
    (hY : leftPath Y (projRight π x) = rightPath Y (projRight π x))
    (hrig : ∀ e : Edge (N + 1), ¬ Incident (0 : Fin (N + 2)) e →
      FibreLeftRigidAtN A π e (leftPath R x e)) :
    leftPath R x = rightPath R x := by
  have hproj : projRight π (leftPath R x) = projRight π (rightPath R x) := by
    rw [leftPath_projRight hdesc hx, rightPath_projRight hdesc hx, hY]
  exact paths_eq_of_projRight_eq_of_fibreLeftRigidAtN A R domain π hA hloc x hx hΩ hproj hrig

/-- **Global arbitrary-`N` subquotient criterion (right descent):** if `R` descends along `π` to a
global `N`-simplex map `Y` and `A` is fibre-left-rigid on the face opposite `0`, then `R` is an
`(N + 1)`-simplex map. -/
theorem isNSimplexMap_of_subquotient_right
    (A : Edge (N + 1) → X → Matrix (Tri (N + 1)) (Tri (N + 1)) K)
    (R : (Fin (N + 1) → X) → Fin (N + 1) → X)
    (π : X → Z) (Y : (Fin N → Z) → Fin N → Z)
    (hA : ∀ e a, Supported e (A e a) ∧ (A e a).det ≠ 0)
    (hloc : LocalIff (factorOf blockProj A) R)
    (hdesc : DescendsRightN R (fun _ ↦ True) π Y)
    (hY : IsNSimplexMap Y)
    (hΩ : ∀ x, OmegaN (blockLabels A (leftPath R x)))
    (hrig : ∀ e : Edge (N + 1), ¬ Incident (0 : Fin (N + 2)) e →
      ∀ a, FibreLeftRigidAtN A π e a) :
    IsNSimplexMap R := fun x ↦
  paths_eq_of_subquotient_right A R (fun _ ↦ True) π Y hA (LocalIff.localIffOn hloc) hdesc x
    ⟨runDomain_true _ x, runDomain_true _ x⟩ (hΩ x) (hY _) (fun e he ↦ hrig e he _)

/-- **One-state arbitrary-`N` subquotient theorem (left descent / face opposite vertex `N + 1`):**
mirror of `paths_eq_of_projRight_eq_of_fibreLeftRigidAtN` using fibre right-rigidity on edges not
incident to `Fin.last (N + 1)` and one-star recovery at `Fin.last (N + 1)` via `leftPath`. -/
theorem paths_eq_of_projLeft_eq_of_fibreRightRigidAtN
    (A : Edge (N + 1) → X → Matrix (Tri (N + 1)) (Tri (N + 1)) K)
    (R : (Fin (N + 1) → X) → Fin (N + 1) → X) (domain : (Fin (N + 1) → X) → Prop)
    (π : X → Z)
    (hA : ∀ e a, Supported e (A e a) ∧ (A e a).det ≠ 0)
    (hloc : LocalIffOn (factorOf blockProj A) R domain)
    (x : State (N + 1) X) (hx : PathsDomain R domain x)
    (hΩ : OmegaN (blockLabels A (leftPath R x)))
    (hproj : projLeft π (leftPath R x) = projLeft π (rightPath R x))
    (hrig : ∀ e : Edge (N + 1), ¬ Incident (Fin.last (N + 1)) e →
      FibreRightRigidAtN A π e (leftPath R x e)) :
    leftPath R x = rightPath R x := by
  obtain ⟨g, hg⟩ := endpoints_torus hA hloc.refactorizes x hx hΩ
  have hπ : ∀ e : Edge (N + 1), ¬ Incident (Fin.last (N + 1)) e →
      π (rightPath R x e) = π (leftPath R x e) := by
    intro e heN
    obtain ⟨e₀, rfl⟩ := exists_embLeftEdge_of_not_incident_last heN
    exact (congrFun hproj e₀).symm
  obtain ⟨hg1, _, hface⟩ := peel_left_of_fibreRightRigidAtN hg hπ hrig
  -- 1. Edges not incident to Fin.last (N + 1): equal matrices, hence equal labels.
  have hnotN : ∀ e : Edge (N + 1), ¬ Incident (Fin.last (N + 1)) e →
      leftPath R x e = rightPath R x e := by
    intro e heN
    obtain ⟨hl, hr⟩ := hface e heN
    have hmat : A e (leftPath R x e) = A e (rightPath R x e) := by
      have he := congrFun hg e
      simp only [blockLabels, tact, hl, hr, dgU_one, one_mul, mul_one] at he
      exact he.symm
    exact eq_of_factor_eq_run hloc (List.finRange (N + 2)) x hx.1
      ⟨e.1.1, List.mem_finRange _, Or.inl rfl⟩ (rightPath R x e)
      (by change blockProj e (A e (leftPath R x e)) = _; rw [hmat]; rfl)
  -- 2. Star of Fin.last (N + 1): remaining gauge scalars preserve the star product at Fin.last;
  --    local uniqueness at the last step of `leftPath` recovers the star of Fin.last (N + 1).
  have hLdom := hx.1
  rw [finRange_succ_eq_append (N + 1), runDomain_append] at hLdom
  set yL := run R ((List.finRange (N + 1)).map Fin.castSucc) x
  have hdomN : domain (readStar (Fin.last (N + 1)) yL) := hLdom.2.1
  have hleft_eq : leftPath R x = step R (Fin.last (N + 1)) yL := by
    rw [leftPath, finRange_succ_eq_append (N + 1), run_append]
    rfl
  have hstarL : readStar (Fin.last (N + 1)) (leftPath R x) = R (readStar (Fin.last (N + 1)) yL) := by
    funext k
    rw [hleft_eq]
    exact step_starEdge R (Fin.last (N + 1)) yL k
  have hprod_eq :
      (List.ofFn fun k ↦ factorOf blockProj A (starEdge (Fin.last (N + 1)) k)
        (readStar (Fin.last (N + 1)) (rightPath R x) k)).prod =
      (List.ofFn fun k ↦ factorOf blockProj A (starEdge (Fin.last (N + 1)) k)
        (readStar (Fin.last (N + 1)) (leftPath R x) k)).prod := by
    have hmap : ∀ z : State (N + 1) X,
        (List.ofFn fun k ↦ factorOf blockProj A (starEdge (Fin.last (N + 1)) k)
          (readStar (Fin.last (N + 1)) z k)) =
        (starList (Fin.last (N + 1))).map (fun e ↦ blockLabels A z e) := by
      intro z
      simp only [starList, List.map_ofFn, Function.comp_def, factorOf, readStar, blockLabels]
      congr 1
      funext k
      exact blockProj_of_supported (hA _ _).1
    rw [hmap (rightPath R x), hmap (leftPath R x), hg]
    exact starLast_prod_tact g hg1 (blockLabels A (leftPath R x)) (fun e ↦ (hA e _).1)
  have hlocR :
      (List.ofFn fun k ↦ factorOf blockProj A (starEdge (Fin.last (N + 1)) k)
        (readStar (Fin.last (N + 1)) yL k)).reverse.prod =
      (List.ofFn fun k ↦ factorOf blockProj A (starEdge (Fin.last (N + 1)) k)
        (readStar (Fin.last (N + 1)) (rightPath R x) k)).prod := by
    rw [hprod_eq, hstarL]
    exact (hloc (Fin.last (N + 1)) (readStar (Fin.last (N + 1)) yL) hdomN
      (R (readStar (Fin.last (N + 1)) yL))).mpr rfl
  have hstarN : readStar (Fin.last (N + 1)) (rightPath R x) =
      readStar (Fin.last (N + 1)) (leftPath R x) := by
    rw [hstarL]
    exact (hloc (Fin.last (N + 1)) (readStar (Fin.last (N + 1)) yL) hdomN _).mp hlocR
  funext e
  by_cases heN : Incident (Fin.last (N + 1)) e
  · have h := congrFun hstarN (starIndex (Fin.last (N + 1)) e heN)
    simpa only [readStar, starEdge_starIndex] using h.symm
  · exact hnotN e heN

/-- **Pointwise arbitrary-`N` subquotient criterion (left descent, slots `0, …, N - 1` → `Y`).** -/
theorem paths_eq_of_subquotient_left
    (A : Edge (N + 1) → X → Matrix (Tri (N + 1)) (Tri (N + 1)) K)
    (R : (Fin (N + 1) → X) → Fin (N + 1) → X) (domain : (Fin (N + 1) → X) → Prop)
    (π : X → Z) (Y : (Fin N → Z) → Fin N → Z)
    (hA : ∀ e a, Supported e (A e a) ∧ (A e a).det ≠ 0)
    (hloc : LocalIffOn (factorOf blockProj A) R domain)
    (hdesc : DescendsLeftN R domain π Y)
    (x : State (N + 1) X) (hx : PathsDomain R domain x)
    (hΩ : OmegaN (blockLabels A (leftPath R x)))
    (hY : leftPath Y (projLeft π x) = rightPath Y (projLeft π x))
    (hrig : ∀ e : Edge (N + 1), ¬ Incident (Fin.last (N + 1)) e →
      FibreRightRigidAtN A π e (leftPath R x e)) :
    leftPath R x = rightPath R x := by
  have hproj : projLeft π (leftPath R x) = projLeft π (rightPath R x) := by
    rw [leftPath_projLeft hdesc hx, rightPath_projLeft hdesc hx, hY]
  exact paths_eq_of_projLeft_eq_of_fibreRightRigidAtN A R domain π hA hloc x hx hΩ hproj hrig

/-- **Global arbitrary-`N` subquotient criterion (left descent):** mirror of
`isNSimplexMap_of_subquotient_right`. -/
theorem isNSimplexMap_of_subquotient_left
    (A : Edge (N + 1) → X → Matrix (Tri (N + 1)) (Tri (N + 1)) K)
    (R : (Fin (N + 1) → X) → Fin (N + 1) → X)
    (π : X → Z) (Y : (Fin N → Z) → Fin N → Z)
    (hA : ∀ e a, Supported e (A e a) ∧ (A e a).det ≠ 0)
    (hloc : LocalIff (factorOf blockProj A) R)
    (hdesc : DescendsLeftN R (fun _ ↦ True) π Y)
    (hY : IsNSimplexMap Y)
    (hΩ : ∀ x, OmegaN (blockLabels A (leftPath R x)))
    (hrig : ∀ e : Edge (N + 1), ¬ Incident (Fin.last (N + 1)) e →
      ∀ a, FibreRightRigidAtN A π e a) :
    IsNSimplexMap R := fun x ↦
  paths_eq_of_subquotient_left A R (fun _ ↦ True) π Y hA (LocalIff.localIffOn hloc) hdesc x
    ⟨runDomain_true _ x, runDomain_true _ x⟩ (hΩ x) (hY _) (fun e he ↦ hrig e he _)

end MainCriteriaN

end IntegrableSystems.Simplex.YBSubquotient
