module

public import IntegrableSystems.Simplex.GaugeClass7.TriGeneric
public import IntegrableSystems.Simplex.GaugeClass3.GenericRigid

/-!
# The local map of `X_g` satisfies the tetrahedron equation

`X_g = {[[a, 0], [c, d]] : a d = d + g c − (1 + g) c d}` in the chart
`(t, d) ↦ [[1 + g t − (1 + g) t d, 0], [t d, d]]` (`TriFamily.lean`).

* `tetrahedron_of_pathsDomain`: over every field and for every `g`, at every state whose eight local
  calls (four on each path) lie in `Domain g`, the two tetrahedron paths of `localMap g` agree.
* `generically_tetrahedron`: over a field of characteristic zero with `g ≠ 0`, `1 + g ≠ 0`, the
  polynomial family `polyBlock g` on `𝔸²` has a local map `polyMap g` satisfying the tetrahedron
  equation at a generic state.

Proof. The two endpoints have the same six-factor product, so on `Omega6` their labels differ by one
element of the gauge group `Gauge6` (`GaugeClass3.exists_endpoint_gauge`; the `Omega6` and
invertibility hypotheses hold because every endpoint label is an output of a call in `Domain g`).
The family is rigid on neither side, so rigidity cannot kill the gauge element. Instead, the
`d`-coordinates of slots `1`, `3`, `5` of the two endpoints agree (`light`: these coordinates only
involve the small closed forms listed there, an explicit rational identity), and these three
equalities, the shape of the gauge action and membership in `X_g` force every gauge parameter to
be `1` (`gauge_eq_one_of_light`). Then the endpoints agree by local uniqueness
(`GaugeClass3.paths_eq_of_gauge_one`). The generic form uses dominance of the step maps
(`TriGeneric.dominantSteps`) to put the eight calls in `Domain g` at a generic state.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass7.Tri

open MvPolynomial Matrix
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.GaugeClass IntegrableSystems.Simplex.GaugeClass3
open IntegrableSystems.Simplex.TGL2Algebraic (Generically tripleOf stateOf mapTriple conjMap
  pairEquiv pairEquiv_apply onTriple_conjMap paths_conjMap_iff)
open IntegrableSystems.Simplex.TGL2BirCurveGeneric (DominantSteps generically_pathsDomain)

/-! ### The eight calls of the two paths -/

section Paths

variable {X : Type*} (R : Triple X → Triple X) (s : State X)

/-- Output of the first call of the left path. -/
def ly0 : Triple X := R (s 0, s 1, s 2)
/-- Output of the second call of the left path. -/
def ly1 : Triple X := R ((ly0 R s).1, s 3, s 4)
/-- Output of the third call of the left path. -/
def ly2 : Triple X := R ((ly0 R s).2.1, (ly1 R s).2.1, s 5)
/-- Output of the fourth call of the left path. -/
def ly3 : Triple X := R ((ly0 R s).2.2, (ly1 R s).2.2, (ly2 R s).2.2)

/-- Output of the first call of the right path. -/
def rz0 : Triple X := R (s 2, s 4, s 5)
/-- Output of the second call of the right path. -/
def rz1 : Triple X := R (s 1, s 3, (rz0 R s).2.2)
/-- Output of the third call of the right path. -/
def rz2 : Triple X := R (s 0, (rz1 R s).2.1, (rz0 R s).2.1)
/-- Output of the fourth call of the right path. -/
def rz3 : Triple X := R ((rz2 R s).1, (rz1 R s).1, (rz0 R s).1)

theorem leftInputs_eq :
    leftInputs R s 0 = (s 0, s 1, s 2) ∧
    leftInputs R s 1 = ((ly0 R s).1, s 3, s 4) ∧
    leftInputs R s 2 = ((ly0 R s).2.1, (ly1 R s).2.1, s 5) ∧
    leftInputs R s 3 = ((ly0 R s).2.2, (ly1 R s).2.2, (ly2 R s).2.2) := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;>
    simp [leftInputs, ly0, ly1, ly2, step₁₂₃, step₁₂₄, step₁₃₄, onTriple, readTriple]

theorem rightInputs_eq :
    rightInputs R s 0 = (s 2, s 4, s 5) ∧
    rightInputs R s 1 = (s 1, s 3, (rz0 R s).2.2) ∧
    rightInputs R s 2 = (s 0, (rz1 R s).2.1, (rz0 R s).2.1) ∧
    rightInputs R s 3 = ((rz2 R s).1, (rz1 R s).1, (rz0 R s).1) := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;>
    simp [rightInputs, rz0, rz1, rz2, step₂₃₄, step₁₃₄, step₁₂₄, onTriple, readTriple]

theorem leftPath_eq :
    leftPath R s = ![(ly1 R s).1, (ly2 R s).1, (ly3 R s).1, (ly2 R s).2.1, (ly3 R s).2.1,
      (ly3 R s).2.2] := by
  funext i
  fin_cases i <;>
    simp [leftPath, ly0, ly1, ly2, ly3, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple]

theorem rightPath_eq :
    rightPath R s = ![(rz3 R s).1, (rz3 R s).2.1, (rz3 R s).2.2, (rz2 R s).2.1, (rz2 R s).2.2,
      (rz1 R s).2.2] := by
  funext i
  fin_cases i <;>
    simp [rightPath, rz0, rz1, rz2, rz3, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple,
      readTriple]

/-- The eight inputs of a state in `PathsDomain`, displayed. -/
theorem pathsDomain_iff (D : Triple X → Prop) :
    PathsDomain R D s ↔
      (D (s 0, s 1, s 2) ∧ D ((ly0 R s).1, s 3, s 4) ∧ D ((ly0 R s).2.1, (ly1 R s).2.1, s 5) ∧
        D ((ly0 R s).2.2, (ly1 R s).2.2, (ly2 R s).2.2)) ∧
      (D (s 2, s 4, s 5) ∧ D (s 1, s 3, (rz0 R s).2.2) ∧ D (s 0, (rz1 R s).2.1, (rz0 R s).2.1) ∧
        D ((rz2 R s).1, (rz1 R s).1, (rz0 R s).1)) := by
  obtain ⟨l0, l1, l2, l3⟩ := leftInputs_eq R s
  obtain ⟨r0, r1, r2, r3⟩ := rightInputs_eq R s
  constructor
  · intro h
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [← l0]; exact (h 0).1
    · rw [← l1]; exact (h 1).1
    · rw [← l2]; exact (h 2).1
    · rw [← l3]; exact (h 3).1
    · rw [← r0]; exact (h 0).2
    · rw [← r1]; exact (h 1).2
    · rw [← r2]; exact (h 2).2
    · rw [← r3]; exact (h 3).2
  · rintro ⟨⟨h0, h1, h2, h3⟩, k0, k1, k2, k3⟩ i
    fin_cases i
    · exact ⟨l0 ▸ h0, r0 ▸ k0⟩
    · exact ⟨l1 ▸ h1, r1 ▸ k1⟩
    · exact ⟨l2 ▸ h2, r2 ▸ k2⟩
    · exact ⟨l3 ▸ h3, r3 ▸ k3⟩

variable {Y : Type*} (e : Y ≃ X)

theorem pathsDomain_conjMap (D : Triple X → Prop) (t : State X) :
    PathsDomain (conjMap e R) (fun q ↦ D (mapTriple e q)) (e.symm ∘ t) ↔ PathsDomain R D t := by
  have hl (k : Fin 4) : leftInputs (conjMap e R) (e.symm ∘ t) k =
      mapTriple e.symm (leftInputs R t k) := by
    fin_cases k <;>
      simp only [leftInputs, step₁₂₃, step₁₂₄, step₁₃₄, onTriple_conjMap] <;> rfl
  have hr (k : Fin 4) : rightInputs (conjMap e R) (e.symm ∘ t) k =
      mapTriple e.symm (rightInputs R t k) := by
    fin_cases k <;>
      simp only [rightInputs, step₂₃₄, step₁₃₄, step₁₂₄, onTriple_conjMap] <;> rfl
  have hm (q : Triple X) : mapTriple e (mapTriple e.symm q) = q := by
    simp [mapTriple]
  simp only [PathsDomain, hl, hr, hm]

end Paths

/-! ### The light coordinates -/

variable {K : Type*} [Field K] (g : K)

section Light

theorem xmap_d1 (q : Triple (Label K)) :
    (xmap g q).1.2 =
      -(g * q.1.2 * q.2.1.2 * (1 + g * q.2.2.1 - (1 + g) * q.2.2.1 * q.2.2.2)) / polyN g q := rfl

theorem xmap_d2 (q : Triple (Label K)) :
    (xmap g q).2.1.2 = g * q.2.1.2 * q.2.2.2 / polyE g q := rfl

theorem xmap_t3 (q : Triple (Label K)) : (xmap g q).2.2.1 = q.1.2 * q.2.2.1 / q.2.1.2 := rfl

theorem xmap_d3 (q : Triple (Label K)) : (xmap g q).2.2.2 = polyE g q / g := rfl

theorem polyE_def (q : Triple (Label K)) :
    polyE g q = g + (1 + g) * q.2.1.2 * (q.2.2.2 - 1) := rfl

theorem polyN_def (q : Triple (Label K)) :
    polyN g q = (1 + g) ^ 2 * q.1.2 * q.2.1.2 * q.2.2.1 * (q.2.2.2 - 1) + g * q.1.2 * q.2.2.1 -
      g * q.2.1.2 := rfl

/-- **The light coordinates agree.** If every call of both paths of `R` lies in `Domain g` and `R`
is the closed form `xmap g` there, the `d`-coordinates of slots `5`, `3`, `1` of the two endpoints
agree. -/
theorem light (R : Triple (Label K) → Triple (Label K)) (s : State (Label K))
    (hs : PathsDomain R (Domain g) s) (hRx : ∀ q, Domain g q → R q = xmap g q) :
    (leftPath R s 5).2 = (rightPath R s 5).2 ∧ (leftPath R s 3).2 = (rightPath R s 3).2 ∧
      (leftPath R s 1).2 = (rightPath R s 1).2 := by
  rw [pathsDomain_iff] at hs
  obtain ⟨⟨dl0, dl1, dl2, dl3⟩, dr0, dr1, dr2, dr3⟩ := hs
  rw [leftPath_eq, rightPath_eq]
  simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  -- the eight outputs are the closed form
  have y0 : ly0 R s = xmap g (s 0, s 1, s 2) := hRx _ dl0
  have y1 : ly1 R s = xmap g ((ly0 R s).1, s 3, s 4) := hRx _ dl1
  have y2 : ly2 R s = xmap g ((ly0 R s).2.1, (ly1 R s).2.1, s 5) := hRx _ dl2
  have y3 : ly3 R s = xmap g ((ly0 R s).2.2, (ly1 R s).2.2, (ly2 R s).2.2) := hRx _ dl3
  have z0 : rz0 R s = xmap g (s 2, s 4, s 5) := hRx _ dr0
  have z1 : rz1 R s = xmap g (s 1, s 3, (rz0 R s).2.2) := hRx _ dr1
  have z2 : rz2 R s = xmap g (s 0, (rz1 R s).2.1, (rz0 R s).2.1) := hRx _ dr2
  have z3 : rz3 R s = xmap g ((rz2 R s).1, (rz1 R s).1, (rz0 R s).1) := hRx _ dr3
  obtain ⟨hg, -, hD1, hD2, hE12, -⟩ := domain_facts g _ dl0
  obtain ⟨-, -, -, -, hE34, -⟩ := domain_facts g _ dl1
  obtain ⟨-, -, -, -, hEl2, hNl2⟩ := domain_facts g _ dl2
  obtain ⟨-, -, hD4, -, hE45, hNR1⟩ := domain_facts g _ dr0
  obtain ⟨-, -, -, -, hEr1, hNr1⟩ := domain_facts g _ dr1
  simp only [polyE_def, polyN_def] at hE12 hE34 hE45 hNR1
  -- names for the base coordinates
  set D1 := (s 1).2
  set D2 := (s 2).2
  set D3 := (s 3).2
  set D4 := (s 4).2
  set D5 := (s 5).2
  set T5 := (s 5).1
  set h := 1 + g with hh
  set E12 := g + h * D1 * (D2 - 1)
  set E34 := g + h * D3 * (D4 - 1)
  set E45 := g + h * D4 * (D5 - 1)
  set NR1 := h ^ 2 * D2 * D4 * T5 * (D5 - 1) + g * D2 * T5 - g * D4
  set α5 := 1 + g * T5 - h * T5 * D5
  set P345 := h * D3 * D4 * D5 - h * D3 + g
  set Q345 := h ^ 2 * D3 * D4 * D5 - h ^ 2 * D3 * D4 + g ^ 2
  set Big1 := h ^ 2 * D1 * D2 * D3 * D4 * D5 * T5 - g * h * D1 * D2 * D3 * D4 * T5 -
    h * D1 * D2 * D3 * D4 - h * D1 * D2 * D3 * T5 + g * D1 * D2 * T5 + h * D1 * D3 * D4 -
    g * D3 * D4
  set Big2 := h ^ 3 * D1 * D2 * D3 * D4 * D5 * T5 - h ^ 3 * D1 * D2 * D3 * D4 * T5 +
    g ^ 2 * D1 * D2 * T5 - g ^ 2 * D3 * D4
  -- left path
  have a1 : (ly0 R s).2.1.2 = g * D1 * D2 / E12 := by rw [y0, xmap_d2, polyE_def]
  have a2 : (ly1 R s).2.1.2 = g * D3 * D4 / E34 := by rw [y1, xmap_d2, polyE_def]
  have a3 : (ly1 R s).2.2.2 = E34 / g := by rw [y1, xmap_d3, polyE_def]
  have a4 : polyE g ((ly0 R s).2.1, (ly1 R s).2.1, s 5) = g * P345 / E34 := by
    rw [polyE_def]
    simp only
    rw [a2]
    field_simp
    ring
  have a5 : polyN g ((ly0 R s).2.1, (ly1 R s).2.1, s 5) = g ^ 2 * Big1 / (E12 * E34) := by
    rw [polyN_def]
    simp only
    rw [a1, a2]
    field_simp
    ring
  have hP : P345 ≠ 0 := by
    intro h0; apply hEl2; rw [a4, h0]; simp
  have hB1 : Big1 ≠ 0 := by
    intro h0; apply hNl2; rw [a5, h0]; simp
  have a6 : (ly2 R s).2.1.2 = g * D3 * D4 * D5 / P345 := by
    rw [y2, xmap_d2, a4]
    simp only
    rw [a2]
    field_simp
    rfl
  have a7 : (ly2 R s).2.2.2 = P345 / E34 := by
    rw [y2, xmap_d3, a4]
    field_simp
  have a8 : (ly2 R s).1.2 = -(g * D1 * D2 * D3 * D4 * α5) / Big1 := by
    rw [y2, xmap_d1, a5]
    simp only
    rw [a1, a2]
    field_simp
    ring
  have a9 : (ly3 R s).2.2.2 = Q345 / g ^ 2 := by
    rw [y3, xmap_d3, polyE_def]
    simp only
    rw [a3, a7]
    field_simp
    ring
  -- right path
  have b0 : (rz0 R s).2.2.2 = E45 / g := by rw [z0, xmap_d3, polyE_def]
  have b0' : (rz0 R s).2.2.1 = D2 * T5 / D4 := by rw [z0, xmap_t3]
  have b0'' : (rz0 R s).2.1.2 = g * D4 * D5 / E45 := by rw [z0, xmap_d2, polyE_def]
  have b0''' : (rz0 R s).1.2 = -(g * D2 * D4 * α5) / NR1 := by rw [z0, xmap_d1, polyN_def]
  have b1 : polyE g (s 1, s 3, (rz0 R s).2.2) = Q345 / g := by
    rw [polyE_def]
    simp only
    rw [b0]
    field_simp
    ring
  have b2 : polyN g (s 1, s 3, (rz0 R s).2.2) = Big2 / (D4 * g) := by
    rw [polyN_def]
    simp only
    rw [b0, b0']
    field_simp
    ring
  have hQ : Q345 ≠ 0 := by
    intro h0; apply hEr1; rw [b1, h0]; simp
  have hB2 : Big2 ≠ 0 := by
    intro h0; apply hNr1; rw [b2, h0]; simp
  have b3 : (rz1 R s).2.2.2 = Q345 / g ^ 2 := by
    rw [z1, xmap_d3, b1]
    field_simp
  have b4 : (rz1 R s).2.1.2 = g * D3 * E45 / Q345 := by
    rw [z1, xmap_d2, b1]
    simp only
    rw [b0]
    field_simp
    rfl
  have b5 : (rz1 R s).1.2 = g * D1 * D3 * NR1 / Big2 := by
    rw [z1, xmap_d1, b2]
    simp only
    rw [b0, b0']
    field_simp
    ring
  have b6 : polyE g (s 0, (rz1 R s).2.1, (rz0 R s).2.1) = g ^ 2 * P345 / Q345 := by
    rw [polyE_def]
    simp only
    rw [b4, b0'']
    field_simp
    ring
  have b7 : (rz2 R s).2.1.2 = g * D3 * D4 * D5 / P345 := by
    rw [z2, xmap_d2, b6]
    simp only
    rw [b4, b0'']
    field_simp
  have b8 : polyE g ((rz2 R s).1, (rz1 R s).1, (rz0 R s).1) = g ^ 2 * Big1 / Big2 := by
    rw [polyE_def]
    simp only
    rw [b5, b0''']
    field_simp
    ring
  have b9 : (rz3 R s).2.1.2 = -(g * D1 * D2 * D3 * D4 * α5) / Big1 := by
    rw [z3, xmap_d2, b8]
    simp only
    rw [b5, b0''']
    field_simp
  exact ⟨a9.trans b3.symm, a6.trans b7.symm, a8.trans b9.symm⟩

end Light

/-! ### The gauge argument -/

section Gauge

/-- The upper-left entry `1 + g t − (1 + g) t d` of a block. -/
def alphaL (l : Label K) : K := 1 + g * l.1 - (1 + g) * l.1 * l.2

theorem rel_entries {x y z w : K} {l r : Label K} (h : block g r = dg x y * block g l * dg z w) :
    alphaL g r = x * alphaL g l * z ∧ r.1 * r.2 = y * (l.1 * l.2) * z ∧ r.2 = y * l.2 * w := by
  have h00 := congrFun (congrFun h 0) 0
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp [block, dg, Matrix.mul_apply, Fin.sum_univ_succ] at h00 h10 h11
  refine ⟨?_, ?_, ?_⟩
  · simp only [alphaL]; linear_combination h00
  · linear_combination h10
  · linear_combination h11

/-- A relation `r = diag(x, y) · l · diag(z, w)` with `y z = 1`, equal `d`-coordinates and nonzero
entries forces `r = l` and `x z = 1`. -/
theorem rel_trivial {x y z w : K} {l r : Label K} (h : block g r = dg x y * block g l * dg z w)
    (hd : r.2 = l.2) (hl : l.2 ≠ 0) (ha : alphaL g l ≠ 0) (hyz : y * z = 1) :
    r = l ∧ x * z = 1 := by
  obtain ⟨e1, e2, e3⟩ := rel_entries g h
  have ht : r.1 = l.1 := by
    have : r.1 * l.2 = l.1 * l.2 := by
      linear_combination e2 + l.1 * l.2 * hyz - r.1 * hd
    exact mul_right_cancel₀ hl this
  have hrl : r = l := Prod.ext ht hd
  refine ⟨hrl, ?_⟩
  rw [hrl] at e1
  have : (x * z) * alphaL g l = 1 * alphaL g l := by linear_combination -e1
  exact mul_right_cancel₀ ha this

theorem unit_eq_one {u : Kˣ} (h : (u : K) = 1) : u = 1 := Units.val_eq_one.mp h

theorem unit_inv_eq_one {u : Kˣ} (h : ((u⁻¹ : Kˣ) : K) = 1) : u = 1 :=
  inv_eq_one.mp (Units.val_eq_one.mp h)

/-- **The gauge element is trivial.** If the right endpoint labels are a gauge transform of the
left ones, the left endpoint has nonzero `d`-coordinates and upper-left entries, and the
`d`-coordinates of slots `1`, `3`, `5` agree, the gauge element is `1`. -/
theorem gauge_eq_one_of_light {sL sR : State (Label K)} {g6 : Gauge6 K}
    (hg : labels (block g) sR = act6 g6 (labels (block g) sL))
    (hnd : ∀ i, (sL i).2 ≠ 0 ∧ alphaL g (sL i) ≠ 0)
    (h1 : (sR 1).2 = (sL 1).2) (h3 : (sR 3).2 = (sL 3).2) (h5 : (sR 5).2 = (sL 5).2) :
    g6 = 1 := by
  obtain ⟨p, q⟩ := g6
  have r5 : block g (sR 5) = dg (((q 2)⁻¹ : Kˣ) : K) (((q 3)⁻¹ : Kˣ) : K) * block g (sL 5) *
      dg 1 1 := by
    rw [dg_one_one, mul_one]; exact congrFun hg 5
  have r3 : block g (sR 3) = dg (((q 0)⁻¹ : Kˣ) : K) 1 * block g (sL 3) * dg 1 (p 3 : K) :=
    congrFun hg 3
  have r4 : block g (sR 4) = dg (((q 1)⁻¹ : Kˣ) : K) (((p 3)⁻¹ : Kˣ) : K) * block g (sL 4) *
      dg 1 (q 3 : K) := congrFun hg 4
  have r1 : block g (sR 1) = dg (((p 0)⁻¹ : Kˣ) : K) 1 * block g (sL 1) *
      dg (q 0 : K) (p 2 : K) := congrFun hg 1
  have r2 : block g (sR 2) = dg (((p 1)⁻¹ : Kˣ) : K) (((p 2)⁻¹ : Kˣ) : K) * block g (sL 2) *
      dg (q 1 : K) (q 2 : K) := congrFun hg 2
  -- slot 5: `q 3 = 1`, `q 2 = 1`
  have eq3 : q 3 = 1 := by
    obtain ⟨-, -, e⟩ := rel_entries g r5
    rw [h5] at e
    refine unit_inv_eq_one (mul_right_cancel₀ (hnd 5).1 ?_)
    linear_combination -e
  have eq2 : q 2 = 1 := by
    obtain ⟨-, e⟩ := rel_trivial g r5 h5 (hnd 5).1 (hnd 5).2
      (by rw [eq3, inv_one, Units.val_one, one_mul])
    exact unit_inv_eq_one (by linear_combination e)
  -- slot 3: `p 3 = 1`, `q 0 = 1`
  have ep3 : p 3 = 1 := by
    obtain ⟨-, -, e⟩ := rel_entries g r3
    rw [h3] at e
    refine unit_eq_one (mul_left_cancel₀ (hnd 3).1 ?_)
    linear_combination -e
  have eq0 : q 0 = 1 := by
    obtain ⟨-, e⟩ := rel_trivial g r3 h3 (hnd 3).1 (hnd 3).2 (one_mul 1)
    exact unit_inv_eq_one (by linear_combination e)
  -- slot 4: `q 1 = 1`
  have eq1 : q 1 = 1 := by
    rw [ep3, eq3, inv_one, Units.val_one] at r4
    have hd : (sR 4).2 = (sL 4).2 := by
      obtain ⟨-, -, e⟩ := rel_entries g r4
      linear_combination e
    obtain ⟨-, e⟩ := rel_trivial g r4 hd (hnd 4).1 (hnd 4).2 (one_mul 1)
    exact unit_inv_eq_one (by linear_combination e)
  -- slot 1: `p 2 = 1`, `p 0 = 1`
  have ep2 : p 2 = 1 := by
    obtain ⟨-, -, e⟩ := rel_entries g r1
    rw [h1] at e
    refine unit_eq_one (mul_left_cancel₀ (hnd 1).1 ?_)
    linear_combination -e
  have ep0 : p 0 = 1 := by
    rw [eq0, ep2, Units.val_one] at r1
    obtain ⟨-, e⟩ := rel_trivial g r1 h1 (hnd 1).1 (hnd 1).2 (one_mul 1)
    exact unit_inv_eq_one (by linear_combination e)
  -- slot 2: `p 1 = 1`
  have ep1 : p 1 = 1 := by
    rw [ep2, eq1, eq2, inv_one, Units.val_one] at r2
    have hd : (sR 2).2 = (sL 2).2 := by
      obtain ⟨-, -, e⟩ := rel_entries g r2
      linear_combination e
    obtain ⟨-, e⟩ := rel_trivial g r2 hd (hnd 2).1 (hnd 2).2 (one_mul 1)
    exact unit_inv_eq_one (by linear_combination e)
  have hp : p = 1 := funext fun r ↦ by fin_cases r <;> assumption
  have hq : q = 1 := funext fun r ↦ by fin_cases r <;> assumption
  rw [hp, hq]
  rfl

end Gauge

/-! ### The tetrahedron equation -/

theorem det_ne_zero_iff (l : Label K) :
    (block g l).det ≠ 0 ↔ l.2 ≠ 0 ∧ alphaL g l ≠ 0 := by
  rw [block_det, blockDet, alphaL, mul_ne_zero_iff, and_comm]

/-- **The tetrahedron equation on an explicit open set.** At every state whose eight calls lie in
`Domain g`, the two tetrahedron paths of `localMap g` agree. Every field, every `g`. -/
theorem tetrahedron_of_pathsDomain (s : State (Label K))
    (hs : PathsDomain (localMap g) (Domain g) s) :
    leftPath (localMap g) s = rightPath (localMap g) s := by
  have hs' := hs
  rw [pathsDomain_iff] at hs'
  obtain ⟨⟨dl0, dl1, dl2, dl3⟩, dr0, dr1, dr2, dr3⟩ := hs'
  -- endpoint labels are outputs of calls in the domain
  have hL : ∀ i, (block g (leftPath (localMap g) s i)).det ≠ 0 := by
    have k1 := localMap_det_ne_zero g _ dl1
    have k2 := localMap_det_ne_zero g _ dl2
    have k3 := localMap_det_ne_zero g _ dl3
    intro i
    rw [leftPath_eq]
    fin_cases i
    exacts [k1.1, k2.1, k3.1, k2.2.1, k3.2.1, k3.2.2]
  have hR : ∀ i, (block g (rightPath (localMap g) s i)).det ≠ 0 := by
    have k1 := localMap_det_ne_zero g _ dr1
    have k2 := localMap_det_ne_zero g _ dr2
    have k3 := localMap_det_ne_zero g _ dr3
    intro i
    rw [rightPath_eq]
    fin_cases i
    exacts [k3.1, k3.2.1, k3.2.2, k2.2.1, k2.2.2, k1.2.2]
  have hnd : ∀ i, (leftPath (localMap g) s i).2 ≠ 0 ∧ alphaL g (leftPath (localMap g) s i) ≠ 0 :=
    fun i ↦ (det_ne_zero_iff g _).mp (hL i)
  have hΩ : Omega6 (labels (block g) (leftPath (localMap g) s)) := by
    refine ⟨hL, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [labels, block, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
        cons_val_fin_one]
    exacts [(hnd 1).2, (hnd 1).1, (hnd 3).2, (hnd 3).1, (hnd 4).2, (hnd 4).1]
  have hD : ∀ q, Domain g q → ∀ q', LocalEquation (block g) q q' ↔ q' = localMap g q :=
    fun q hq q' ↦ local_iff g q hq q'
  obtain ⟨g6, hg6⟩ := exists_endpoint_gauge (block g) (localMap g) (Domain g) hD s hs hΩ hR
  obtain ⟨h5, h3, h1⟩ := light g (localMap g) s hs (fun q hq ↦ localMap_eq g q hq)
  exact paths_eq_of_gauge_one (block g) (localMap g) (Domain g) hD s hs hg6
    (gauge_eq_one_of_light g hg6 hnd h1.symm h3.symm h5.symm)

/-! ### Generic form -/

omit [Field K] in
theorem stateOf_eq (x : Fin 6 × Fin 2 → K) :
    stateOf x = (pairEquiv K).symm ∘ (pairEquiv K ∘ stateOf x) := by
  funext k
  exact ((pairEquiv K).symm_apply_apply (stateOf x k)).symm

/-- **The tetrahedron equation at a generic state.** Over a field of characteristic zero with
`g ≠ 0` and `1 + g ≠ 0`, the explicit local map `polyMap g` of the polynomial family `polyBlock g`
on `𝔸²` satisfies the tetrahedron equation at a generic state, with all eight calls in the
domain of the closed form. -/
theorem generically_tetrahedron [CharZero K] (hg : g ≠ 0) (hg1 : 1 + g ≠ 0) :
    Generically fun x : Fin 6 × Fin 2 → K ↦
      PathsDomain (localMap g) (Domain g) (pairEquiv K ∘ stateOf x) ∧
        leftPath (polyMap g) (stateOf x) = rightPath (polyMap g) (stateOf x) := by
  have hP := generically_pathsDomain (dominantSteps g hg hg1).1
    (G := fun q ↦ Domain g (mapTriple (pairEquiv K) q)) (generically_domain g hg hg1)
  refine hP.mono fun x hx ↦ ?_
  rw [stateOf_eq x, polyMap, pathsDomain_conjMap] at hx
  have hT := tetrahedron_of_pathsDomain g _ hx
  refine ⟨hx, ?_⟩
  rw [stateOf_eq x, polyMap, paths_conjMap_iff]
  exact hT

end IntegrableSystems.Simplex.GaugeClass7.Tri
