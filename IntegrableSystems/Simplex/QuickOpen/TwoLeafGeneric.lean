module

public import IntegrableSystems.Simplex.QuickOpen.TwoLeafTE

/-!
# The two-leaf family: reduction of the two paths to one leaf, and the generic statements

Notation of `TwoLeaf`. Assume `2 ≠ 0` and `3 ≠ 0` in `K`.

A block of the two-leaf family is `diag(κ, δ) · L₁(b / κ, c / δ)`, where `L₁ = Leaf.block 1` and
`(κ, δ)` are the parameters of the leaf. In a six-factor word, move every diagonal factor to the
left. The diagonal factors commute, so their product is the same for every word. Each `L₁` factor
is conjugated by the diagonal factors that were on its right, and a diagonal conjugation of
`L₁(b, c)` is `L₁(b t, c / t)`. So each word has its own rescaling of the six labels, with scale
factors `τ : Fin 6 → K` that depend on the six leaves:

    norm τ x m = (b_m τ_m / κ_m, c_m / (τ_m δ_m)).

A local move of the two-leaf family is then a local move of `L₁` at the rescaled labels, because
the local map of `L₁` commutes with the torus action of diagonal conjugations (`localMap_tsc`).

* `norm_onTriple`: one local move, for scale factors `τ`, `τ'` that satisfy `FaceCond`.
* `tau0`, `tauL1`, `tauL2`, `tauL3`, `tau4`, `tauR1`, `tauR2`, `tauR3`: the scale factors of the
  words of the two paths. Both paths start at `tau0` and end at `tau4`.
* `norm_leftPath`, `norm_rightPath`: the left and right paths of `localMap` are the left and right
  paths of `Leaf.localMap 1` at the rescaled state. No hypothesis on the state.
* `tetrahedron_iff_leaf`: **for every state, the tetrahedron equation of the two-leaf family holds
  if and only if the tetrahedron equation of the leaf `L₁` holds at the rescaled state.**
* `pathsDomain_iff_leaf`: for every state, the eight inputs of the two paths lie in `Domain` if
  and only if the eight inputs of the two paths of `L₁` at the rescaled state lie in
  `Leaf.Domain 1` (the guard of `L₁` is invariant under the torus action, `domain_tsc`).

Generic statements, over an infinite field, for every choice of leaves:

* `generically_local_iff`, `generically_inverse_local_iff`: for each leaf triple `σ`, for generic
  coordinates `y ∈ K⁶`, the local equation with input `labTriple σ y` has the unique output
  `localMap`, and the local equation with output `labTriple σ y` has the unique input `invMap`.
* `generically_tetrahedron`: for each leaf pattern `σ : Fin 6 → Bool`, for generic coordinates
  `x ∈ K¹²`, the two paths of `localMap` agree at the state `labState σ x`. The proof uses
  `Leaf.generically_tetrahedron` for `κ = 1` and `tetrahedron_iff_leaf`.
* `generically_pathsDomain`: for each leaf pattern, the eight inputs of the two paths at
  `labState σ x` lie in `Domain` for generic `x`. The proof uses `Leaf.dominantSteps` for `κ = 1`
  and `pathsDomain_iff_leaf`.

The `2 ^ 6` sets `{labState σ x}` are the irreducible components of `X⁶`, each a copy of `𝔸¹²`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.QuickOpen.TwoLeaf

open Matrix MvPolynomial
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic (Generically stateOf conjMap pairEquiv
  paths_conjMap_iff pathsDomain_iff onTriple_conjMap mapTriple)
open IntegrableSystems.Simplex.TGL2BirCurveGeneric (Dominant generically_comp
  generically_comp_injective dominant_of_rightInverse RatOn onTriple_apply)

variable {K : Type*} [Field K]

/-- Close a goal that is an identity of field expressions. -/
local macro "field_id" : tactic =>
  `(tactic| first | rfl | (field_simp; done) | (field_simp; ring) | ring)

/-! ### The torus action that commutes with the local map of `L₁` -/

/-- The action of `t` on a label: `L₁(b t, c / t)` is a diagonal conjugate of `L₁(b, c)`. -/
def tor (t : K) (l : K × K) : K × K := (l.1 * t, l.2 / t)

/-- The action of the diagonal conjugation `diag(1, a, a c)` on a triple of labels. -/
def tsc (a c : K) (q : Triple (K × K)) : Triple (K × K) :=
  (tor a q.1, tor (a * c) q.2.1, tor c q.2.2)

/-- The action of the diagonal conjugation on the six entries. -/
def sixScale (a c : K) (M : Leaf.Six K) : Leaf.Six K :=
  ⟨M.m12 * a, M.m13 * (a * c), M.m21 / a, M.m23 * c, M.m31 / (a * c), M.m32 / c⟩

theorem reverse_tsc {a c : K} (ha : a ≠ 0) (hc : c ≠ 0) (q : Triple (K × K)) :
    Leaf.reverse 1 (tsc a c q) = sixScale a c (Leaf.reverse 1 q) := by
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩⟩ := q
  ext <;> simp only [Leaf.reverse, tsc, tor, sixScale] <;> field_id

/-- The numerator of `b₂` in `Leaf.solve 1`. -/
def sb2 (M : Leaf.Six K) : K := (1 + M.m32 * M.m23) * M.m13 - M.m23 * M.m12

theorem solve_one (M : Leaf.Six K) :
    Leaf.solve 1 M = ((M.m12 - M.m32 * M.m13, M.m21 / (sb2 M * M.m31 + 1)), (sb2 M, M.m31),
      (M.m23 - sb2 M * (M.m21 / (sb2 M * M.m31 + 1)), M.m32)) := by
  simp [Leaf.solve, sb2]

theorem solve_sixScale {a c : K} (ha : a ≠ 0) (hc : c ≠ 0) (M : Leaf.Six K) :
    Leaf.solve 1 (sixScale a c M) = tsc a c (Leaf.solve 1 M) := by
  have hb : sb2 (sixScale a c M) = sb2 M * (a * c) := by
    simp only [sb2, sixScale]
    field_id
  have hd : sb2 (sixScale a c M) * (sixScale a c M).m31 + 1 = sb2 M * M.m31 + 1 := by
    rw [hb]
    simp only [sixScale]
    field_id
  have hc1 : (sixScale a c M).m21 / (sb2 M * M.m31 + 1) = M.m21 / (sb2 M * M.m31 + 1) / a :=
    div_right_comm _ _ _
  rw [solve_one, solve_one, hd, hb, hc1]
  generalize M.m21 / (sb2 M * M.m31 + 1) = e
  generalize sb2 M = B
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) <;>
    simp only [sixScale, tsc, tor] <;> field_id

/-- **The local map of `L₁` commutes with the torus action.** No hypothesis on the input. -/
theorem localMap_tsc {a c : K} (ha : a ≠ 0) (hc : c ≠ 0) (q : Triple (K × K)) :
    Leaf.localMap 1 (tsc a c q) = tsc a c (Leaf.localMap 1 q) := by
  rw [Leaf.localMap, Leaf.localMap, reverse_tsc ha hc, solve_sixScale ha hc]

/-! ### One local move in rescaled labels -/

section Triple

variable {κ₁ δ₁ κ₂ δ₂ κ₃ δ₃ : K}

/-- The input rescaling, times a torus element, in terms of three scale factors. -/
theorem nrm_rinG (hκ₁ : κ₁ ≠ 0) (hδ₁ : δ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hδ₂ : δ₂ ≠ 0) (hκ₃ : κ₃ ≠ 0)
    (hδ₃ : δ₃ ≠ 0) {a c t₂ t₃ : K} (ha : a ≠ 0) (hc : c ≠ 0) (e₂ : t₂ = a * c / κ₁)
    (e₃ : t₃ = c * δ₂ / δ₁) (q : Triple (K × K)) :
    (sc (a / κ₁) (1 / (a * δ₁)) q.1, sc (t₂ / κ₂) (1 / (t₂ * δ₂)) q.2.1,
        sc (t₃ / κ₃) (1 / (t₃ * δ₃)) q.2.2) =
      tsc a c (rinG κ₁ δ₁ κ₂ δ₂ κ₃ δ₃ q) := by
  subst e₂ e₃
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) <;>
    simp only [tsc, tor, rinG, sc] <;> field_id

/-- The output rescaling, times the same torus element, in terms of three scale factors. -/
theorem nrm_routG (hκ₁ : κ₁ ≠ 0) (hδ₁ : δ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hδ₂ : δ₂ ≠ 0) (hκ₃ : κ₃ ≠ 0)
    (hδ₃ : δ₃ ≠ 0) {a c t₁ t₂ : K} (ha : a ≠ 0) (hc : c ≠ 0) (e₁ : t₁ = a * κ₃ / κ₂)
    (e₂ : t₂ = a * c * δ₃) (r : Triple (K × K)) :
    (sc (t₁ / κ₁) (1 / (t₁ * δ₁)) r.1, sc (t₂ / κ₂) (1 / (t₂ * δ₂)) r.2.1,
        sc (c / κ₃) (1 / (c * δ₃)) r.2.2) =
      tsc a c (routG κ₁ δ₁ κ₂ δ₂ κ₃ δ₃ r) := by
  subst e₁ e₂
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) <;>
    simp only [tsc, tor, routG, sc] <;> field_id

end Triple

/-- A supported update commutes with slot-dependent maps `f` (before) and `g` (after) if `g = f`
at the unchanged slots and the triple maps commute at the three updated slots. -/
theorem onTriple_semiconj {S T : Type*} (f g : Fin 6 → S → T) (R : Triple S → Triple S)
    (R' : Triple T → Triple T) {i j k : Fin 6} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : State S) (hoff : ∀ m, m ≠ i → m ≠ j → m ≠ k → g m (x m) = f m (x m))
    (hface : (g i (R (readTriple x i j k)).1, g j (R (readTriple x i j k)).2.1,
      g k (R (readTriple x i j k)).2.2) = R' (f i (x i), f j (x j), f k (x k))) :
    (fun m ↦ g m (onTriple R i j k x m)) = onTriple R' i j k (fun m ↦ f m (x m)) := by
  funext m
  have hr : readTriple (fun m ↦ f m (x m)) i j k = (f i (x i), f j (x j), f k (x k)) := rfl
  rw [onTriple_apply R', hr, ← hface]
  show g m (onTriple R i j k x m) = _
  rw [onTriple_apply R]
  by_cases hmk : m = k
  · subst hmk
    simp
  · by_cases hmj : m = j
    · subst hmj
      simp [hmk]
    · by_cases hmi : m = i
      · subst hmi
        simp [hmk, hmj]
      · simp [hmk, hmj, hmi, hoff m hmi hmj hmk]

/-- The rescaling of the label in slot `m`, with scale factor `τ m` and parameters `κ m`, `δ m`. -/
def nrm (κ δ τ : Fin 6 → K) (m : Fin 6) (x : Lab K) : K × K :=
  sc (τ m / κ m) (1 / (τ m * δ m)) x.2

/-- The rescaling of a state: its coordinates in terms of `L₁`. -/
def norm (κ δ τ : Fin 6 → K) (x : State (Lab K)) : State (K × K) := fun m ↦ nrm κ δ τ m (x m)

/-- The parameters `κ` of six leaves. -/
def kapS (σ : Fin 6 → Bool) : Fin 6 → K := fun m ↦ kap K (σ m)

/-- The parameters `δ` of six leaves. -/
def delS (σ : Fin 6 → Bool) : Fin 6 → K := fun m ↦ del K (σ m)

/-- The leaves of a state. -/
def leafS (s : State (Lab K)) : Fin 6 → Bool := fun m ↦ (s m).1

/-- The conditions on the scale factors before (`τ`) and after (`τ'`) a local move on the slots
`(i, j, k)`: they differ from the input and output rescalings of the triple by one torus element,
with parameters `a = τ i` and `c = τ' k`, and they agree at the other slots. -/
structure FaceCond (κ δ : Fin 6 → K) (i j k : Fin 6) (τ τ' : Fin 6 → K) : Prop where
  a_ne : τ i ≠ 0
  c_ne : τ' k ≠ 0
  hj : τ j = τ i * τ' k / κ i
  hk : τ k = τ' k * δ j / δ i
  hi' : τ' i = τ i * κ k / κ j
  hj' : τ' j = τ i * τ' k * δ k
  off : ∀ m, m ≠ i → m ≠ j → m ≠ k → τ' m = τ m

/-- **One local move.** In rescaled labels, a local move of the two-leaf family on a state with
leaves `σ` is a local move of `L₁`. -/
theorem norm_onTriple (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (σ : Fin 6 → Bool) {i j k : Fin 6}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {τ τ' : Fin 6 → K}
    (hc : FaceCond (kapS σ) (delS σ) i j k τ τ') (x : State (Lab K))
    (hσ : ∀ m, (x m).1 = σ m) :
    norm (kapS σ) (delS σ) τ' (onTriple localMap i j k x) =
      onTriple (Leaf.localMap 1) i j k (norm (kapS σ) (delS σ) τ x) := by
  have hk₁ := kap_ne_zero h2 h3 (σ i)
  have hk₂ := kap_ne_zero h2 h3 (σ j)
  have hk₃ := kap_ne_zero h2 h3 (σ k)
  have hd₁ := del_ne_zero h2 (σ i)
  have hd₂ := del_ne_zero h2 (σ j)
  have hd₃ := del_ne_zero h2 (σ k)
  refine onTriple_semiconj (nrm (kapS σ) (delS σ) τ) (nrm (kapS σ) (delS σ) τ') localMap
    (Leaf.localMap 1) hij hik hjk x (fun m hi hj hk ↦ ?_) ?_
  · simp only [nrm, hc.off m hi hj hk]
  · have hl : leaves (readTriple x i j k) = (σ i, σ j, σ k) := by
      simp only [leaves, readTriple, hσ]
    have hloc : coords (localMap (readTriple x i j k)) =
        routInv (σ i, σ j, σ k)
          (Leaf.localMap 1 (rin (σ i, σ j, σ k) (coords (readTriple x i j k)))) := by
      rw [localMap, coords_attach, hl]
    have hB : (nrm (kapS σ) (delS σ) τ' i (localMap (readTriple x i j k)).1,
        nrm (kapS σ) (delS σ) τ' j (localMap (readTriple x i j k)).2.1,
        nrm (kapS σ) (delS σ) τ' k (localMap (readTriple x i j k)).2.2) =
        tsc (τ i) (τ' k) (rout (σ i, σ j, σ k) (coords (localMap (readTriple x i j k)))) :=
      nrm_routG hk₁ hd₁ hk₂ hd₂ hk₃ hd₃ hc.a_ne hc.c_ne hc.hi' hc.hj'
        (coords (localMap (readTriple x i j k)))
    have hA : (nrm (kapS σ) (delS σ) τ i (x i), nrm (kapS σ) (delS σ) τ j (x j),
        nrm (kapS σ) (delS σ) τ k (x k)) =
        tsc (τ i) (τ' k) (rin (σ i, σ j, σ k) (coords (readTriple x i j k))) :=
      nrm_rinG hk₁ hd₁ hk₂ hd₂ hk₃ hd₃ hc.a_ne hc.c_ne hc.hj hc.hk (coords (readTriple x i j k))
    rw [hB, hA, hloc, rout_routInv h2 h3, localMap_tsc hc.a_ne hc.c_ne]

/-! ### The scale factors of the words of the two paths -/

section Tau

variable (κ δ : Fin 6 → K)

/-- The scale factors of the initial word `5 4 3 2 1 0`. -/
def tau0 : Fin 6 → K :=
  ![1, 1 / κ 0, δ 1 / δ 0, 1 / (κ 0 * κ 1), δ 3 / (δ 0 * κ 2), δ 3 * δ 4 / (δ 1 * δ 2)]

/-- The scale factors after the first move of the left path. -/
def tauL1 : Fin 6 → K :=
  ![κ 2 / κ 1, δ 2, 1, 1 / (κ 0 * κ 1), δ 3 / (δ 0 * κ 2), δ 3 * δ 4 / (δ 1 * δ 2)]

/-- The scale factors after the second move of the left path. -/
def tauL2 : Fin 6 → K :=
  ![κ 2 * κ 4 / (κ 1 * κ 3), δ 2, 1, δ 4 / κ 1, 1 / κ 2, δ 3 * δ 4 / (δ 1 * δ 2)]

/-- The scale factors after the third move of the left path. -/
def tauL3 : Fin 6 → K :=
  ![κ 2 * κ 4 / (κ 1 * κ 3), δ 2 * κ 5 / κ 3, 1, δ 4 * δ 5, 1 / κ 2, δ 4 / δ 2]

/-- The scale factors of the final word `0 1 2 3 4 5`. -/
def tau4 : Fin 6 → K :=
  ![κ 2 * κ 4 / (κ 1 * κ 3), δ 2 * κ 5 / κ 3, κ 5 / κ 4, δ 4 * δ 5, δ 5, 1]

/-- The scale factors after the first move of the right path. -/
def tauR1 : Fin 6 → K :=
  ![1, 1 / κ 0, δ 1 * κ 5 / (δ 0 * κ 4), 1 / (κ 0 * κ 1), δ 3 * δ 5 / δ 0, δ 3 / δ 1]

/-- The scale factors after the second move of the right path. -/
def tauR2 : Fin 6 → K :=
  ![1, κ 5 / (κ 0 * κ 3), δ 1 * κ 5 / (δ 0 * κ 4), δ 5 / κ 0, δ 3 * δ 5 / δ 0, 1]

/-- The scale factors after the third move of the right path. -/
def tauR3 : Fin 6 → K :=
  ![κ 4 / κ 3, κ 5 / (κ 0 * κ 3), δ 1 * κ 5 / (δ 0 * κ 4), δ 4 * δ 5, δ 5, 1]

variable {κ δ}

/-- Prove that an explicit scale factor is not zero. -/
local macro "tau_ne" : tactic =>
  `(tactic| (
    simp only [tau0, tauL1, tauL2, tauL3, tau4, tauR1, tauR2, tauR3, Matrix.cons_val]
    first
    | exact one_ne_zero
    | assumption
    | (apply div_ne_zero <;> first | assumption | exact one_ne_zero)))

/-- Prove an identity between explicit scale factors. -/
local macro "tau_eq" : tactic =>
  `(tactic| (
    simp only [tau0, tauL1, tauL2, tauL3, tau4, tauR1, tauR2, tauR3, Matrix.cons_val] <;>
      field_id))

/-- Prove that two explicit tuples of scale factors agree at a slot not in the face. -/
local macro "tau_off" : tactic =>
  `(tactic| (
    intro m hi hj hk
    fin_cases m <;>
      first
      | exact absurd rfl hi
      | exact absurd rfl hj
      | exact absurd rfl hk
      | rfl))

/-- Prove a `FaceCond` between two explicit tuples of scale factors. -/
local macro "face_cond" : tactic =>
  `(tactic| exact ⟨by tau_ne, by tau_ne, by tau_eq, by tau_eq, by tau_eq, by tau_eq, by tau_off⟩)

variable (hκ : ∀ m, κ m ≠ 0) (hδ : ∀ m, δ m ≠ 0)
include hκ hδ

theorem faceCond_L1 : FaceCond κ δ 0 1 2 (tau0 κ δ) (tauL1 κ δ) := by
  have k0 := hκ 0; have k1 := hκ 1; have k2 := hκ 2; have k3 := hκ 3; have k4 := hκ 4
  have k5 := hκ 5; have d0 := hδ 0; have d1 := hδ 1; have d2 := hδ 2; have d3 := hδ 3
  have d4 := hδ 4; have d5 := hδ 5
  face_cond

theorem faceCond_L2 : FaceCond κ δ 0 3 4 (tauL1 κ δ) (tauL2 κ δ) := by
  have k0 := hκ 0; have k1 := hκ 1; have k2 := hκ 2; have k3 := hκ 3; have k4 := hκ 4
  have k5 := hκ 5; have d0 := hδ 0; have d1 := hδ 1; have d2 := hδ 2; have d3 := hδ 3
  have d4 := hδ 4; have d5 := hδ 5
  face_cond

theorem faceCond_L3 : FaceCond κ δ 1 3 5 (tauL2 κ δ) (tauL3 κ δ) := by
  have k0 := hκ 0; have k1 := hκ 1; have k2 := hκ 2; have k3 := hκ 3; have k4 := hκ 4
  have k5 := hκ 5; have d0 := hδ 0; have d1 := hδ 1; have d2 := hδ 2; have d3 := hδ 3
  have d4 := hδ 4; have d5 := hδ 5
  face_cond

theorem faceCond_L4 : FaceCond κ δ 2 4 5 (tauL3 κ δ) (tau4 κ δ) := by
  have k0 := hκ 0; have k1 := hκ 1; have k2 := hκ 2; have k3 := hκ 3; have k4 := hκ 4
  have k5 := hκ 5; have d0 := hδ 0; have d1 := hδ 1; have d2 := hδ 2; have d3 := hδ 3
  have d4 := hδ 4; have d5 := hδ 5
  face_cond

theorem faceCond_R1 : FaceCond κ δ 2 4 5 (tau0 κ δ) (tauR1 κ δ) := by
  have k0 := hκ 0; have k1 := hκ 1; have k2 := hκ 2; have k3 := hκ 3; have k4 := hκ 4
  have k5 := hκ 5; have d0 := hδ 0; have d1 := hδ 1; have d2 := hδ 2; have d3 := hδ 3
  have d4 := hδ 4; have d5 := hδ 5
  face_cond

theorem faceCond_R2 : FaceCond κ δ 1 3 5 (tauR1 κ δ) (tauR2 κ δ) := by
  have k0 := hκ 0; have k1 := hκ 1; have k2 := hκ 2; have k3 := hκ 3; have k4 := hκ 4
  have k5 := hκ 5; have d0 := hδ 0; have d1 := hδ 1; have d2 := hδ 2; have d3 := hδ 3
  have d4 := hδ 4; have d5 := hδ 5
  face_cond

theorem faceCond_R3 : FaceCond κ δ 0 3 4 (tauR2 κ δ) (tauR3 κ δ) := by
  have k0 := hκ 0; have k1 := hκ 1; have k2 := hκ 2; have k3 := hκ 3; have k4 := hκ 4
  have k5 := hκ 5; have d0 := hδ 0; have d1 := hδ 1; have d2 := hδ 2; have d3 := hδ 3
  have d4 := hδ 4; have d5 := hδ 5
  face_cond

theorem faceCond_R4 : FaceCond κ δ 0 1 2 (tauR3 κ δ) (tau4 κ δ) := by
  have k0 := hκ 0; have k1 := hκ 1; have k2 := hκ 2; have k3 := hκ 3; have k4 := hκ 4
  have k5 := hκ 5; have d0 := hδ 0; have d1 := hδ 1; have d2 := hδ 2; have d3 := hδ 3
  have d4 := hδ 4; have d5 := hδ 5
  face_cond

theorem tau0_ne_zero (m : Fin 6) : tau0 κ δ m ≠ 0 := by
  fin_cases m <;> simp [tau0, hκ, hδ]

theorem tau4_ne_zero (m : Fin 6) : tau4 κ δ m ≠ 0 := by
  fin_cases m <;> simp [tau4, hκ, hδ]

end Tau

/-! ### The two paths -/

theorem kapS_ne_zero (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (σ : Fin 6 → Bool) (m : Fin 6) :
    kapS (K := K) σ m ≠ 0 := kap_ne_zero h2 h3 _

theorem delS_ne_zero (h2 : (2 : K) ≠ 0) (σ : Fin 6 → Bool) (m : Fin 6) :
    delS (K := K) σ m ≠ 0 := del_ne_zero h2 _

/-- **The left path** of the two-leaf family is the left path of `L₁` in rescaled labels. -/
theorem norm_leftPath (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (s : State (Lab K)) :
    norm (kapS (leafS s)) (delS (leafS s)) (tau4 (kapS (leafS s)) (delS (leafS s)))
        (leftPath localMap s) =
      leftPath (Leaf.localMap 1)
        (norm (kapS (leafS s)) (delS (leafS s)) (tau0 (kapS (leafS s)) (delS (leafS s))) s) := by
  have hκ := kapS_ne_zero h2 h3 (leafS s)
  have hδ := delS_ne_zero h2 (leafS s)
  have e1 := norm_onTriple h2 h3 (leafS s) (i := 0) (j := 1) (k := 2) (by decide) (by decide)
    (by decide) (faceCond_L1 hκ hδ) s (fun _ ↦ rfl)
  have e2 := norm_onTriple h2 h3 (leafS s) (i := 0) (j := 3) (k := 4) (by decide) (by decide)
    (by decide) (faceCond_L2 hκ hδ) (onTriple localMap 0 1 2 s)
    (fun m ↦ by rw [leaf_onTriple]; rfl)
  have e3 := norm_onTriple h2 h3 (leafS s) (i := 1) (j := 3) (k := 5) (by decide) (by decide)
    (by decide) (faceCond_L3 hκ hδ) (onTriple localMap 0 3 4 (onTriple localMap 0 1 2 s))
    (fun m ↦ by rw [leaf_onTriple, leaf_onTriple]; rfl)
  have e4 := norm_onTriple h2 h3 (leafS s) (i := 2) (j := 4) (k := 5) (by decide) (by decide)
    (by decide) (faceCond_L4 hκ hδ)
    (onTriple localMap 1 3 5 (onTriple localMap 0 3 4 (onTriple localMap 0 1 2 s)))
    (fun m ↦ by rw [leaf_onTriple, leaf_onTriple, leaf_onTriple]; rfl)
  unfold leftPath step₂₃₄ step₁₃₄ step₁₂₄ step₁₂₃
  rw [e4, e3, e2, e1]

/-- **The right path** of the two-leaf family is the right path of `L₁` in rescaled labels. -/
theorem norm_rightPath (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (s : State (Lab K)) :
    norm (kapS (leafS s)) (delS (leafS s)) (tau4 (kapS (leafS s)) (delS (leafS s)))
        (rightPath localMap s) =
      rightPath (Leaf.localMap 1)
        (norm (kapS (leafS s)) (delS (leafS s)) (tau0 (kapS (leafS s)) (delS (leafS s))) s) := by
  have hκ := kapS_ne_zero h2 h3 (leafS s)
  have hδ := delS_ne_zero h2 (leafS s)
  have e1 := norm_onTriple h2 h3 (leafS s) (i := 2) (j := 4) (k := 5) (by decide) (by decide)
    (by decide) (faceCond_R1 hκ hδ) s (fun _ ↦ rfl)
  have e2 := norm_onTriple h2 h3 (leafS s) (i := 1) (j := 3) (k := 5) (by decide) (by decide)
    (by decide) (faceCond_R2 hκ hδ) (onTriple localMap 2 4 5 s)
    (fun m ↦ by rw [leaf_onTriple]; rfl)
  have e3 := norm_onTriple h2 h3 (leafS s) (i := 0) (j := 3) (k := 4) (by decide) (by decide)
    (by decide) (faceCond_R3 hκ hδ) (onTriple localMap 1 3 5 (onTriple localMap 2 4 5 s))
    (fun m ↦ by rw [leaf_onTriple, leaf_onTriple]; rfl)
  have e4 := norm_onTriple h2 h3 (leafS s) (i := 0) (j := 1) (k := 2) (by decide) (by decide)
    (by decide) (faceCond_R4 hκ hδ)
    (onTriple localMap 0 3 4 (onTriple localMap 1 3 5 (onTriple localMap 2 4 5 s)))
    (fun m ↦ by rw [leaf_onTriple, leaf_onTriple, leaf_onTriple]; rfl)
  unfold rightPath step₂₃₄ step₁₃₄ step₁₂₄ step₁₂₃
  rw [e4, e3, e2, e1]

theorem sc_injective {s t : K} (hs : s ≠ 0) (ht : t ≠ 0) : Function.Injective (sc s t) := by
  rintro ⟨b, c⟩ ⟨b', c'⟩ h
  simp only [sc, Prod.mk.injEq] at h
  rw [mul_right_cancel₀ hs h.1, mul_right_cancel₀ ht h.2]

/-- **Reduction to one leaf.** For every state `s` of the two-leaf family, the two paths of
`localMap` agree at `s` if and only if the two paths of the local map of `L₁ = [[1 + b c, b],
[c, 1]]` agree at the rescaled state. No hypothesis on `s`. -/
theorem tetrahedron_iff_leaf (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (s : State (Lab K)) :
    leftPath localMap s = rightPath localMap s ↔
      leftPath (Leaf.localMap 1)
          (norm (kapS (leafS s)) (delS (leafS s)) (tau0 (kapS (leafS s)) (delS (leafS s))) s) =
        rightPath (Leaf.localMap 1)
          (norm (kapS (leafS s)) (delS (leafS s)) (tau0 (kapS (leafS s)) (delS (leafS s))) s) := by
  have hκ := kapS_ne_zero h2 h3 (leafS s)
  have hδ := delS_ne_zero h2 (leafS s)
  rw [← norm_leftPath h2 h3, ← norm_rightPath h2 h3]
  constructor
  · intro h
    rw [h]
  · intro h
    funext m
    have hm : sc (tau4 (kapS (leafS s)) (delS (leafS s)) m / kapS (leafS s) m)
        (1 / (tau4 (kapS (leafS s)) (delS (leafS s)) m * delS (leafS s) m))
        (leftPath localMap s m).2 =
        sc (tau4 (kapS (leafS s)) (delS (leafS s)) m / kapS (leafS s) m)
          (1 / (tau4 (kapS (leafS s)) (delS (leafS s)) m * delS (leafS s) m))
          (rightPath localMap s m).2 := congrFun h m
    refine Prod.ext ?_ (sc_injective ?_ ?_ hm)
    · rw [leaf_leftPath, leaf_rightPath]
    · exact div_ne_zero (tau4_ne_zero hκ hδ m) (hκ m)
    · exact one_div_ne_zero (mul_ne_zero (tau4_ne_zero hκ hδ m) (hδ m))

/-! ### The domains of the eight local moves -/

theorem guard_sixScale {a c : K} (ha : a ≠ 0) (hc : c ≠ 0) (M : Leaf.Six K) :
    (sixScale a c M).guard 1 = M.guard 1 := by
  simp only [Leaf.Six.guard, sixScale]
  field_id

/-- The domain of the local map of `L₁` is invariant under the torus action. -/
theorem domain_tsc {a c : K} (ha : a ≠ 0) (hc : c ≠ 0) (q : Triple (K × K)) :
    Leaf.Domain 1 (tsc a c q) ↔ Leaf.Domain 1 q := by
  unfold Leaf.Domain
  rw [reverse_tsc ha hc, guard_sixScale ha hc]

/-- The input of a local move of the two-leaf family is in `Domain` if and only if the rescaled
input is in the domain of the local map of `L₁`. -/
theorem domain_readTriple (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (σ : Fin 6 → Bool)
    {i j k : Fin 6} {τ τ' : Fin 6 → K} (hc : FaceCond (kapS σ) (delS σ) i j k τ τ')
    (x : State (Lab K)) (hσ : ∀ m, (x m).1 = σ m) :
    Domain (readTriple x i j k) ↔
      Leaf.Domain 1 (readTriple (norm (kapS σ) (delS σ) τ x) i j k) := by
  have hl : leaves (readTriple x i j k) = (σ i, σ j, σ k) := by
    simp only [leaves, readTriple, hσ]
  have hA : readTriple (norm (kapS σ) (delS σ) τ x) i j k =
      tsc (τ i) (τ' k) (rin (σ i, σ j, σ k) (coords (readTriple x i j k))) :=
    nrm_rinG (kap_ne_zero h2 h3 (σ i)) (del_ne_zero h2 (σ i)) (kap_ne_zero h2 h3 (σ j))
      (del_ne_zero h2 (σ j)) (kap_ne_zero h2 h3 (σ k)) (del_ne_zero h2 (σ k)) hc.a_ne hc.c_ne
      hc.hj hc.hk (coords (readTriple x i j k))
  rw [hA, domain_tsc hc.a_ne hc.c_ne, Domain, hl]

/-- **The eight domain conditions reduce to one leaf.** For every state `s`, the eight inputs of
the two paths of `localMap` lie in `Domain` if and only if the eight inputs of the two paths of
the local map of `L₁` at the rescaled state lie in its domain. -/
theorem pathsDomain_iff_leaf (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (s : State (Lab K)) :
    PathsDomain localMap Domain s ↔
      PathsDomain (Leaf.localMap 1) (Leaf.Domain 1)
        (norm (kapS (leafS s)) (delS (leafS s)) (tau0 (kapS (leafS s)) (delS (leafS s))) s) := by
  have hκ := kapS_ne_zero h2 h3 (leafS s)
  have hδ := delS_ne_zero h2 (leafS s)
  have l1 := norm_onTriple h2 h3 (leafS s) (i := 0) (j := 1) (k := 2) (by decide) (by decide)
    (by decide) (faceCond_L1 hκ hδ) s (fun _ ↦ rfl)
  have l2 := norm_onTriple h2 h3 (leafS s) (i := 0) (j := 3) (k := 4) (by decide) (by decide)
    (by decide) (faceCond_L2 hκ hδ) (onTriple localMap 0 1 2 s)
    (fun m ↦ by rw [leaf_onTriple]; rfl)
  have l3 := norm_onTriple h2 h3 (leafS s) (i := 1) (j := 3) (k := 5) (by decide) (by decide)
    (by decide) (faceCond_L3 hκ hδ) (onTriple localMap 0 3 4 (onTriple localMap 0 1 2 s))
    (fun m ↦ by rw [leaf_onTriple, leaf_onTriple]; rfl)
  have r1 := norm_onTriple h2 h3 (leafS s) (i := 2) (j := 4) (k := 5) (by decide) (by decide)
    (by decide) (faceCond_R1 hκ hδ) s (fun _ ↦ rfl)
  have r2 := norm_onTriple h2 h3 (leafS s) (i := 1) (j := 3) (k := 5) (by decide) (by decide)
    (by decide) (faceCond_R2 hκ hδ) (onTriple localMap 2 4 5 s)
    (fun m ↦ by rw [leaf_onTriple]; rfl)
  have r3 := norm_onTriple h2 h3 (leafS s) (i := 0) (j := 3) (k := 4) (by decide) (by decide)
    (by decide) (faceCond_R3 hκ hδ) (onTriple localMap 1 3 5 (onTriple localMap 2 4 5 s))
    (fun m ↦ by rw [leaf_onTriple, leaf_onTriple]; rfl)
  have dl1 := domain_readTriple h2 h3 (leafS s) (faceCond_L1 hκ hδ) s (fun _ ↦ rfl)
  have dl2 := domain_readTriple h2 h3 (leafS s) (faceCond_L2 hκ hδ) (onTriple localMap 0 1 2 s)
    (fun m ↦ by rw [leaf_onTriple]; rfl)
  have dl3 := domain_readTriple h2 h3 (leafS s) (faceCond_L3 hκ hδ)
    (onTriple localMap 0 3 4 (onTriple localMap 0 1 2 s))
    (fun m ↦ by rw [leaf_onTriple, leaf_onTriple]; rfl)
  have dl4 := domain_readTriple h2 h3 (leafS s) (faceCond_L4 hκ hδ)
    (onTriple localMap 1 3 5 (onTriple localMap 0 3 4 (onTriple localMap 0 1 2 s)))
    (fun m ↦ by rw [leaf_onTriple, leaf_onTriple, leaf_onTriple]; rfl)
  have dr1 := domain_readTriple h2 h3 (leafS s) (faceCond_R1 hκ hδ) s (fun _ ↦ rfl)
  have dr2 := domain_readTriple h2 h3 (leafS s) (faceCond_R2 hκ hδ) (onTriple localMap 2 4 5 s)
    (fun m ↦ by rw [leaf_onTriple]; rfl)
  have dr3 := domain_readTriple h2 h3 (leafS s) (faceCond_R3 hκ hδ)
    (onTriple localMap 1 3 5 (onTriple localMap 2 4 5 s))
    (fun m ↦ by rw [leaf_onTriple, leaf_onTriple]; rfl)
  have dr4 := domain_readTriple h2 h3 (leafS s) (faceCond_R4 hκ hδ)
    (onTriple localMap 0 3 4 (onTriple localMap 1 3 5 (onTriple localMap 2 4 5 s)))
    (fun m ↦ by rw [leaf_onTriple, leaf_onTriple, leaf_onTriple]; rfl)
  rw [l1] at dl2
  rw [l2, l1] at dl3
  rw [l3, l2, l1] at dl4
  rw [r1] at dr2
  rw [r2, r1] at dr3
  rw [r3, r2, r1] at dr4
  rw [pathsDomain_iff, pathsDomain_iff]
  unfold step₂₃₄ step₁₃₄ step₁₂₄ step₁₂₃
  rw [dl1, dl2, dl3, dl4, dr1, dr2, dr3, dr4]

/-! ### Generic statements -/

/-- The eight domain conditions transported along a bijection of label sets. -/
theorem pathsDomain_conjMap {S T : Type*} (e : T ≃ S) (R : Triple S → Triple S)
    (D : Triple S → Prop) (t : State S) :
    PathsDomain (conjMap e R) (fun q ↦ D (mapTriple e q)) (e.symm ∘ t) ↔ PathsDomain R D t := by
  have hl (k : Fin 4) : leftInputs (conjMap e R) (e.symm ∘ t) k =
      mapTriple e.symm (leftInputs R t k) := by
    fin_cases k <;>
      simp only [leftInputs, step₁₂₃, step₁₂₄, step₁₃₄, onTriple_conjMap] <;> rfl
  have hr (k : Fin 4) : rightInputs (conjMap e R) (e.symm ∘ t) k =
      mapTriple e.symm (rightInputs R t k) := by
    fin_cases k <;>
      simp only [rightInputs, step₂₃₄, step₁₃₄, step₁₂₄, onTriple_conjMap] <;> rfl
  have hm (q : Triple S) : mapTriple e (mapTriple e.symm q) = q := by
    simp [mapTriple]
  simp only [PathsDomain, hl, hr, hm]

/-- Multiplication of each coordinate by a nonzero constant is a dominant map. -/
theorem dominant_scale [Infinite K] {ι : Type*} (c : ι → K) (hc : ∀ p, c p ≠ 0) :
    Dominant fun (x : ι → K) (p : ι) ↦ x p * c p :=
  dominant_of_rightInverse (Ψ := fun t p ↦ t p / c p) 1
    (fun p ↦ (RatOn.coord p).mul (RatOn.const (c p)))
    ⟨1, one_ne_zero, fun t _ ↦ ⟨by simp, by funext p; exact div_mul_cancel₀ _ (hc p)⟩⟩

/-- The triple of labels with leaves `σ` and coordinates `y`. -/
def labTriple (σ : Triple Bool) (y : Fin 3 × Fin 2 → K) : Triple (Lab K) :=
  attach σ (Leaf.coordTriple y)

/-- The state with leaves `σ` and coordinates `x`. -/
def labState (σ : Fin 6 → Bool) (x : Fin 6 × Fin 2 → K) : State (Lab K) :=
  fun m ↦ (σ m, (x (m, 0), x (m, 1)))

/-- The scale constants of the input rescaling `rin σ`, as a function of the coordinate. -/
def tripleScale (σ : Triple Bool) (p : Fin 3 × Fin 2) : K :=
  ![![1 / kap K σ.1, 1 / del K σ.1],
    ![1 / (kap K σ.1 * kap K σ.2.1), kap K σ.1 / del K σ.2.1],
    ![del K σ.2.1 / (kap K σ.2.2 * del K σ.1), del K σ.1 / (del K σ.2.1 * del K σ.2.2)]] p.1 p.2

theorem tripleScale_ne_zero (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (σ : Triple Bool)
    (p : Fin 3 × Fin 2) : tripleScale (K := K) σ p ≠ 0 := by
  have hk := kap_ne_zero (K := K) h2 h3
  have hd := del_ne_zero (K := K) h2
  obtain ⟨m, i⟩ := p
  fin_cases m <;> fin_cases i <;> simp [tripleScale, hk, hd]

/-- Exchange the two coordinates of each label. -/
def flip2 (p : Fin 3 × Fin 2) : Fin 3 × Fin 2 := (p.1, ![1, 0] p.2)

theorem flip2_injective : Function.Injective flip2 := by
  have h : Function.Involutive flip2 := by
    rintro ⟨m, i⟩
    fin_cases i <;> rfl
  exact h.injective

/-- For every leaf triple, generic coordinates give an input in the domain of the local map. -/
theorem generically_domain [Infinite K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (σ : Triple Bool) :
    Generically fun y : Fin 3 × Fin 2 → K ↦ Domain (labTriple σ y) :=
  (generically_comp (dominant_scale (tripleScale σ) (tripleScale_ne_zero h2 h3 σ))
    (Leaf.generically_domain (K := K) one_ne_zero)).mono fun _ hy ↦ hy

/-- For every leaf triple, generic coordinates give an output in the domain of the inverse local
map. -/
theorem generically_invDomain [Infinite K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (σ : Triple Bool) : Generically fun y : Fin 3 × Fin 2 → K ↦ InvDomain (labTriple σ y) :=
  (generically_comp_injective flip2 flip2_injective
    (generically_comp (dominant_scale (tripleScale σ) (tripleScale_ne_zero h2 h3 σ))
      (Leaf.generically_domain (K := K) one_ne_zero))).mono fun _ hy ↦ hy

/-- **Generic unique output**, for every leaf triple. -/
theorem generically_local_iff [Infinite K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (σ : Triple Bool) :
    Generically fun y : Fin 3 × Fin 2 → K ↦
      ∀ q', LocalEquation blk (labTriple σ y) q' ↔ q' = localMap (labTriple σ y) :=
  (generically_domain h2 h3 σ).mono fun _ hy q' ↦ local_iff h2 h3 _ hy q'

/-- **Generic unique input**, for every leaf triple. -/
theorem generically_inverse_local_iff [Infinite K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (σ : Triple Bool) :
    Generically fun y : Fin 3 × Fin 2 → K ↦
      ∀ q, LocalEquation blk q (labTriple σ y) ↔ q = invMap (labTriple σ y) :=
  (generically_invDomain h2 h3 σ).mono fun _ hy q ↦ inverse_local_iff h2 h3 _ hy q

/-- The scale constants of the rescaling of a state with leaves `σ`. -/
def stateScale (σ : Fin 6 → Bool) (p : Fin 6 × Fin 2) : K :=
  ![tau0 (kapS σ) (delS σ) p.1 / kapS σ p.1, 1 / (tau0 (kapS σ) (delS σ) p.1 * delS σ p.1)] p.2

theorem stateScale_ne_zero (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (σ : Fin 6 → Bool)
    (p : Fin 6 × Fin 2) : stateScale (K := K) σ p ≠ 0 := by
  have hκ := kapS_ne_zero (K := K) h2 h3 σ
  have hδ := delS_ne_zero (K := K) h2 σ
  obtain ⟨m, i⟩ := p
  fin_cases i
  · exact div_ne_zero (tau0_ne_zero hκ hδ m) (hκ m)
  · exact one_div_ne_zero (mul_ne_zero (tau0_ne_zero hκ hδ m) (hδ m))

omit [Field K] in
theorem stateOf_eq (x : Fin 6 × Fin 2 → K) :
    stateOf x = (pairEquiv K).symm ∘ (pairEquiv K ∘ stateOf x) := by
  funext k
  exact ((pairEquiv K).symm_apply_apply (stateOf x k)).symm

/-- **The tetrahedron equation at a generic state, for every leaf pattern.** Over an infinite
field with `2 ≠ 0` and `3 ≠ 0`, for each choice `σ` of a leaf in each of the six slots, the two
paths of `localMap` agree at the state with leaves `σ` and generic coordinates. -/
theorem generically_tetrahedron [Infinite K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (σ : Fin 6 → Bool) :
    Generically fun x : Fin 6 × Fin 2 → K ↦
      leftPath localMap (labState σ x) = rightPath localMap (labState σ x) := by
  refine (generically_comp (dominant_scale (stateScale σ) (stateScale_ne_zero h2 h3 σ))
    (Leaf.generically_tetrahedron (K := K) one_ne_zero)).mono fun x hx ↦ ?_
  rw [stateOf_eq, Leaf.polyMap, paths_conjMap_iff] at hx
  rw [tetrahedron_iff_leaf h2 h3]
  exact hx

/-- **The eight local moves at a generic state lie in the domain, for every leaf pattern.** So at
a generic state the two paths of `localMap` are compositions of the unique solutions of the local
equation (`local_iff`). -/
theorem generically_pathsDomain [Infinite K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (σ : Fin 6 → Bool) :
    Generically fun x : Fin 6 × Fin 2 → K ↦ PathsDomain localMap Domain (labState σ x) := by
  have hL : Generically fun x : Fin 6 × Fin 2 → K ↦
      PathsDomain (Leaf.polyMap 1) (fun q ↦ Leaf.Domain 1 (mapTriple (pairEquiv K) q))
        (stateOf x) :=
    TGL2BirCurveGeneric.generically_pathsDomain (Leaf.dominantSteps (K := K) one_ne_zero).1
      (G := fun q ↦ Leaf.Domain 1 (mapTriple (pairEquiv K) q))
      (Leaf.generically_domain (K := K) one_ne_zero)
  refine (generically_comp (dominant_scale (stateScale σ) (stateScale_ne_zero h2 h3 σ))
    hL).mono fun x hx ↦ ?_
  rw [stateOf_eq, Leaf.polyMap, pathsDomain_conjMap] at hx
  rw [pathsDomain_iff_leaf h2 h3]
  exact hx

end IntegrableSystems.Simplex.QuickOpen.TwoLeaf

#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.localMap_tsc
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.norm_leftPath
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.norm_rightPath
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.tetrahedron_iff_leaf
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.generically_local_iff
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.generically_inverse_local_iff
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.generically_tetrahedron
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.pathsDomain_iff_leaf
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.generically_pathsDomain
