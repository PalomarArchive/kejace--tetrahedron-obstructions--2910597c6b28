module

public import IntegrableSystems.Simplex.GenericOtherShapes
public import IntegrableSystems.Simplex.GenericOtherShapesSelectedD
public import IntegrableSystems.Simplex.CoordinatewiseGenericShapeAPointwise
public import IntegrableSystems.Simplex.SelectedDGenericShapeAPointwise

/-!
# Other shapes: from points of a Zariski-open set to rational identities

The pointwise bridges for `GenericOtherShapes.lean` and `GenericOtherShapesSelectedD.lean`.
The hypotheses have the form of `CoordinatewiseGenericShapeA.RealizesOnOpen`: the entries are
fractions of polynomials with nonzero denominators, not necessarily reduced, and the matrix
equation is assumed at the points of a nonempty principal open set at which no denominator
vanishes at any of the eight labels.

* `embEq_of_generically`: the identity principle for the 6×6 matrix equation between
  arbitrary 3×3 blocks of rational functions, in any set of coordinates; `embEq_of_matHasValue`
  is the converse at a point.
* Translation, arbitrary 3×3 generator: `realizes_of_realizesOnOpen`,
  `localEquation_of_realizes`, `exists_defined` (the domain is nonempty),
  `period_one_of_realizesOnOpen`, `adjoin_ne_top_of_realizesOnOpen`,
  `eq_C_mul_of_realizesOnOpen`, `realizesOnOpen_one`.
* Translation, shapes B, C, D: `realizesB_of_realizesBOnOpen`, `realizesC_of_realizesCOnOpen`,
  `realizesD_of_realizesDOnOpen`, `period_one_of_realizesBCDOnOpen`, `exists_famDefined` (the
  domain is nonempty).
* Selected D map, shapes B and C: `SelectedD.realizesBAt_of_realizesBOnOpen`,
  `SelectedD.realizesCAt_of_realizesCOnOpen`, the obstructions
  `SelectedD.adjoin_ne_top_of_realizesBOnOpen`, `SelectedD.coordFree_of_realizesCOnOpen`,
  `SelectedD.adjoin_ne_top_of_realizesCOnOpen`, and the nonempty domains
  `SelectedD.exists_domain_point`, `SelectedD.exists_domain_pointC`.
* Selected D map, shape D: `SelectedD.shapeD_pointwise` restates the existing full-chart result.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GenericOtherShapes

open IntegrableSystems.Simplex.TrackT
open LocalTetrahedron3x3

section MatrixValues

open CoordinatewiseGenericShapeA

variable {k : Type*} [Field k] {σ : Type*}

theorem hasValue_zero {p : σ → k} :
    HasValue p (0 : FractionRing (MvPolynomial σ k)) 0 := by
  simpa using HasValue.of_polynomial (p := p) (0 : MvPolynomial σ k)

theorem hasValue_sum {ι : Type*} (s : Finset ι) {p : σ → k}
    {f : ι → FractionRing (MvPolynomial σ k)} {f' : ι → k}
    (h : ∀ i ∈ s, HasValue p (f i) (f' i)) :
    HasValue p (∑ i ∈ s, f i) (∑ i ∈ s, f' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasValue_zero (p := p)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Every entry of the matrix `M` of rational functions is regular at the point `p`, and the
values of the entries form the matrix `M'`. -/
def MatHasValue {m n : Type*} (p : σ → k) (M : Matrix m n (FractionRing (MvPolynomial σ k)))
    (M' : Matrix m n k) : Prop :=
  ∀ i j, HasValue p (M i j) (M' i j)

theorem MatHasValue.mul {l m n : Type*} [Fintype m] {p : σ → k}
    {A : Matrix l m (FractionRing (MvPolynomial σ k))} {A' : Matrix l m k}
    {B : Matrix m n (FractionRing (MvPolynomial σ k))} {B' : Matrix m n k}
    (hA : MatHasValue p A A') (hB : MatHasValue p B B') : MatHasValue p (A * B) (A' * B') := by
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact hasValue_sum _ fun l _ ↦ (hA i l).mul (hB l j)

variable {p : σ → k} {M : Matrix (Fin 3) (Fin 3) (FractionRing (MvPolynomial σ k))}
  {M' : Matrix (Fin 3) (Fin 3) k}

theorem MatHasValue.emb123 (h : MatHasValue p M M') :
    MatHasValue p (emb123 M) (emb123 M') := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | exact h _ _ | exact hasValue_zero | exact HasValue.one

theorem MatHasValue.emb145 (h : MatHasValue p M M') :
    MatHasValue p (emb145 M) (emb145 M') := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | exact h _ _ | exact hasValue_zero | exact HasValue.one

theorem MatHasValue.emb246 (h : MatHasValue p M M') :
    MatHasValue p (emb246 M) (emb246 M') := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | exact h _ _ | exact hasValue_zero | exact HasValue.one

theorem MatHasValue.emb356 (h : MatHasValue p M M') :
    MatHasValue p (emb356 M) (emb356 M') := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | exact h _ _ | exact hasValue_zero | exact HasValue.one

/-- Two matrices of rational functions whose values agree at the points of a nonempty principal
open set are equal. -/
theorem eq_of_generically_matHasValue [Infinite k] {m n : Type*}
    {M N : Matrix m n (FractionRing (MvPolynomial σ k))} {M' N' : (σ → k) → Matrix m n k}
    (h : Generically fun p ↦ MatHasValue p M (M' p) ∧ MatHasValue p N (N' p) ∧ M' p = N' p) :
    M = N := by
  ext i j
  refine Generically.eq (h.mono ?_)
  rintro p ⟨hM, hN, he⟩
  exact ⟨_, _, hM i j, hN i j, congrFun (congrFun he i) j⟩

/-- **The identity principle for the local equation.** The 6×6 matrix equation between eight
3×3 blocks of rational functions follows from the same equation between the values of the
blocks at the points of a nonempty principal open set. No support restriction is made. -/
theorem embEq_of_generically [Infinite k]
    {X Y Z T U V W S : Matrix (Fin 3) (Fin 3) (FractionRing (MvPolynomial σ k))}
    {X' Y' Z' T' U' V' W' S' : (σ → k) → Matrix (Fin 3) (Fin 3) k}
    (h : Generically fun p ↦
      MatHasValue p X (X' p) ∧ MatHasValue p Y (Y' p) ∧ MatHasValue p Z (Z' p) ∧
      MatHasValue p T (T' p) ∧ MatHasValue p U (U' p) ∧ MatHasValue p V (V' p) ∧
      MatHasValue p W (W' p) ∧ MatHasValue p S (S' p) ∧
      emb123 (U' p) * emb145 (V' p) * emb246 (W' p) * emb356 (S' p) =
        emb356 (T' p) * emb246 (Z' p) * emb145 (Y' p) * emb123 (X' p)) :
    emb123 U * emb145 V * emb246 W * emb356 S =
      emb356 T * emb246 Z * emb145 Y * emb123 X := by
  refine eq_of_generically_matHasValue
    (M' := fun p ↦ emb123 (U' p) * emb145 (V' p) * emb246 (W' p) * emb356 (S' p))
    (N' := fun p ↦ emb356 (T' p) * emb246 (Z' p) * emb145 (Y' p) * emb123 (X' p)) (h.mono ?_)
  rintro p ⟨hX, hY, hZ, hT, hU, hV, hW, hS, he⟩
  exact ⟨((hU.emb123.mul hV.emb145).mul hW.emb246).mul hS.emb356,
    ((hT.emb356.mul hZ.emb246).mul hY.emb145).mul hX.emb123, he⟩

/-- Conversely, the matrix equation between blocks of rational functions gives the equation
between their values at every point where all the entries are regular. -/
theorem embEq_of_matHasValue
    {X Y Z T U V W S : Matrix (Fin 3) (Fin 3) (FractionRing (MvPolynomial σ k))}
    {X' Y' Z' T' U' V' W' S' : Matrix (Fin 3) (Fin 3) k}
    (hX : MatHasValue p X X') (hY : MatHasValue p Y Y') (hZ : MatHasValue p Z Z')
    (hT : MatHasValue p T T') (hU : MatHasValue p U U') (hV : MatHasValue p V V')
    (hW : MatHasValue p W W') (hS : MatHasValue p S S')
    (h : emb123 U * emb145 V * emb246 W * emb356 S =
      emb356 T * emb246 Z * emb145 Y * emb123 X) :
    emb123 U' * emb145 V' * emb246 W' * emb356 S' =
      emb356 T' * emb246 Z' * emb145 Y' * emb123 X' := by
  have hl := ((hU.emb123.mul hV.emb145).mul hW.emb246).mul hS.emb356
  have hr := ((hT.emb356.mul hZ.emb246).mul hY.emb145).mul hX.emb123
  rw [h] at hl
  ext i j
  exact (hl i j).unique (hr i j)

end MatrixValues

section TranslationPointwise

open CoordinatewiseGenericShapeA

variable {k : Type*} [Field k]

/-- The 3×3 matrix of rational functions with numerators `A` and denominators `B`. -/
noncomputable def ratMatrix (A B : Matrix (Fin 3) (Fin 3) (Polynomial k)) :
    Matrix (Fin 3) (Fin 3) (RatFunc k) :=
  fun a b ↦ algebraMap (Polynomial k) (RatFunc k) (A a b) /
    algebraMap (Polynomial k) (RatFunc k) (B a b)

/-- Every 3×3 matrix of rational functions is given by numerators and nonzero
denominators. -/
theorem exists_ratMatrix (L : Matrix (Fin 3) (Fin 3) (RatFunc k)) :
    ∃ A B : Matrix (Fin 3) (Fin 3) (Polynomial k), (∀ a b, B a b ≠ 0) ∧ L = ratMatrix A B := by
  have h := fun a b ↦ IsFractionRing.div_surjective (A := Polynomial k) (L a b)
  choose A B hB hf using h
  exact ⟨A, B, fun a b ↦ nonZeroDivisors.ne_zero (hB a b),
    funext fun a ↦ funext fun b ↦ (hf a b).symm⟩

/-- The generator with entries `A a b / B a b`, at a label in `k`. -/
def pointMatrix (A B : Matrix (Fin 3) (Fin 3) (Polynomial k)) (g : k) :
    Matrix (Fin 3) (Fin 3) k :=
  fun a b ↦ (A a b).eval g / (B a b).eval g

/-- No denominator vanishes at any of the eight labels of the input `p = (x, y, z, t)`. -/
def Defined (B : Matrix (Fin 3) (Fin 3) (Polynomial k)) (p : Fin 4 → k) : Prop :=
  ∀ a b j, (B a b).eval (p j) ≠ 0 ∧ (B a b).eval (p j + 1) ≠ 0

/-- The local equation of the translation map holds at the points of a nonempty principal open
subset of `k⁴` at which all eight blocks are defined. A family of any of the shapes A, B, C, D
is the case in which the numerators off the support are zero and the denominators there are
one. -/
def RealizesOnOpen (A B : Matrix (Fin 3) (Fin 3) (Polynomial k)) : Prop :=
  ∃ D : MvPolynomial (Fin 4) k, D ≠ 0 ∧ ∀ p : Fin 4 → k, MvPolynomial.eval p D ≠ 0 →
    Defined B p → LocalEquation (pointMatrix A B) (p 0) (p 1) (p 2) (p 3)
      (p 0 + 1) (p 1 + 1) (p 2 + 1) (p 3 + 1)

theorem hasValue_subst_div {g : InputField k} (hg : Transcendental k g) {p : Fin 4 → k}
    {γ : k} (hγ : HasValue p g γ) (A B : Polynomial k) (hB : B.eval γ ≠ 0) :
    HasValue p (subst g hg (algebraMap (Polynomial k) (RatFunc k) A /
      algebraMap (Polynomial k) (RatFunc k) B)) (A.eval γ / B.eval γ) := by
  rw [map_div₀, subst_algebraMap, subst_algebraMap]
  exact (hasValue_aeval hγ A).div (hasValue_aeval hγ B) hB

theorem generically_eval_ne_zero {g : InputField k} (hg : Transcendental k g)
    {γ : (Fin 4 → k) → k} (hγ : ∀ p, HasValue p g (γ p)) (B : Polynomial k) (hB : B ≠ 0) :
    Generically fun p ↦ B.eval (γ p) ≠ 0 := by
  have hne : Generically fun p ↦ ∃ c, HasValue p (Polynomial.aeval g B) c ∧ c ≠ 0 :=
    Generically.hasValue_ne_zero fun h0 ↦
      hB (transcendental_iff_injective.mp hg (h0.trans (map_zero _).symm))
  refine hne.mono ?_
  rintro p ⟨c, hc, hc0⟩
  rw [(hasValue_aeval (hγ p) B).unique hc]
  exact hc0

/-- At a point where a transcendental label is regular and no denominator vanishes at its
value, the generator at that label is regular with the pointwise value. -/
theorem matHasValue_genM {g : InputField k} (hg : Transcendental k g) {p : Fin 4 → k} {γ : k}
    (hγ : HasValue p g γ) (A B : Matrix (Fin 3) (Fin 3) (Polynomial k))
    (hB : ∀ a b, (B a b).eval γ ≠ 0) :
    MatHasValue p (genM (ratMatrix A B) g) (pointMatrix A B γ) := by
  intro a b
  rw [genM, ev_of_transcendental hg]
  exact hasValue_subst_div hg hγ (A a b) (B a b) (hB a b)

/-- All eight blocks are defined at the points of a nonempty principal open subset of `k⁴`. -/
theorem generically_defined (B : Matrix (Fin 3) (Fin 3) (Polynomial k))
    (hB : ∀ a b, B a b ≠ 0) : Generically fun p : Fin 4 → k ↦ Defined B p := by
  have hξ := algebraicIndependent_coord k
  have h1 : ∀ a b j, Generically fun p : Fin 4 → k ↦ (B a b).eval (p j) ≠ 0 := fun a b j ↦
    generically_eval_ne_zero (k := k) (hξ.transcendental j) (γ := fun p ↦ p j)
      (fun p ↦ (hasValue_coord p j).1) (B a b) (hB a b)
  have h2 : ∀ a b j, Generically fun p : Fin 4 → k ↦ (B a b).eval (p j + 1) ≠ 0 := fun a b j ↦
    generically_eval_ne_zero (k := k) (transcendental_add_one (hξ.transcendental j))
      (γ := fun p ↦ p j + 1) (fun p ↦ (hasValue_coord p j).2) (B a b) (hB a b)
  exact Generically.forall_fintype fun a ↦ Generically.forall_fintype fun b ↦
    Generically.forall_fintype fun j ↦ (h1 a b j).and (h2 a b j)

/-- **The common domain is nonempty.** Over an infinite field, for every nonzero polynomial `D`
and all nonzero denominators there is an input with `D ≠ 0` at which all eight blocks are
defined. -/
theorem exists_defined [Infinite k] (B : Matrix (Fin 3) (Fin 3) (Polynomial k))
    (hB : ∀ a b, B a b ≠ 0) {D : MvPolynomial (Fin 4) k} (hD : D ≠ 0) :
    ∃ p : Fin 4 → k, MvPolynomial.eval p D ≠ 0 ∧ Defined B p :=
  (generically_defined B hB).exists_point hD

/-- **From points to rational functions**, for an arbitrary 3×3 generator. Over an infinite
field, if the local equation of the translation map holds at the points of a nonempty principal
open subset of `k⁴` where it is defined, then it holds as an identity of rational functions of
the four input coordinates. -/
theorem realizes_of_realizesOnOpen [Infinite k] (A B : Matrix (Fin 3) (Fin 3) (Polynomial k))
    (hB : ∀ a b, B a b ≠ 0) (h : RealizesOnOpen A B) : Realizes (ratMatrix A B) (coord k) := by
  have hξ := algebraicIndependent_coord k
  obtain ⟨D, hD, H⟩ := h
  have hD' : Generically fun p : Fin 4 → k ↦ MvPolynomial.eval p D ≠ 0 :=
    ⟨D, hD, fun _ hp ↦ hp⟩
  unfold Realizes LocalEquation
  refine embEq_of_generically
    (X' := fun p ↦ pointMatrix A B (p 0)) (Y' := fun p ↦ pointMatrix A B (p 1))
    (Z' := fun p ↦ pointMatrix A B (p 2)) (T' := fun p ↦ pointMatrix A B (p 3))
    (U' := fun p ↦ pointMatrix A B (p 0 + 1)) (V' := fun p ↦ pointMatrix A B (p 1 + 1))
    (W' := fun p ↦ pointMatrix A B (p 2 + 1)) (S' := fun p ↦ pointMatrix A B (p 3 + 1))
    ((hD'.and (generically_defined B hB)).mono ?_)
  rintro p ⟨hDp, hdef⟩
  have L := fun j ↦ matHasValue_genM (k := k) (hξ.transcendental j) (hasValue_coord p j).1 A B
    fun a b ↦ (hdef a b j).1
  have L1 := fun j ↦ matHasValue_genM (k := k) (transcendental_add_one (hξ.transcendental j))
    (hasValue_coord p j).2 A B fun a b ↦ (hdef a b j).2
  exact ⟨L 0, L 1, L 2, L 3, L1 0, L1 1, L1 2, L1 3, H p hDp hdef⟩

/-- **From rational functions to points.** Conversely, over any field, the identity of rational
functions gives the local equation at every input at which all eight blocks are defined. -/
theorem localEquation_of_realizes (A B : Matrix (Fin 3) (Fin 3) (Polynomial k))
    (h : Realizes (ratMatrix A B) (coord k)) (p : Fin 4 → k) (hp : Defined B p) :
    LocalEquation (pointMatrix A B) (p 0) (p 1) (p 2) (p 3)
      (p 0 + 1) (p 1 + 1) (p 2 + 1) (p 3 + 1) := by
  have hξ := algebraicIndependent_coord k
  have L := fun j ↦ matHasValue_genM (k := k) (hξ.transcendental j) (hasValue_coord p j).1 A B
    fun a b ↦ (hp a b j).1
  have L1 := fun j ↦ matHasValue_genM (k := k) (transcendental_add_one (hξ.transcendental j))
    (hasValue_coord p j).2 A B fun a b ↦ (hp a b j).2
  exact embEq_of_matHasValue (L 0) (L 1) (L 2) (L 3) (L1 0) (L1 1) (L1 2) (L1 3) h

/-- **Pointwise period one**, for an arbitrary 3×3 generator, over every infinite field. -/
theorem period_one_of_realizesOnOpen [Infinite k]
    (A B : Matrix (Fin 3) (Fin 3) (Polynomial k)) (hB : ∀ a b, B a b ≠ 0)
    (h : RealizesOnOpen A B) (a b : Fin 3) :
    shift 1 (ratMatrix A B a b) = ratMatrix A B a b :=
  period_one_of_realizes (algebraicIndependent_coord k) (realizes_of_realizesOnOpen A B hB h) a b

/-- **Pointwise obstruction**, for an arbitrary 3×3 generator: over every infinite field the
entries do not generate `k(T)`. -/
theorem adjoin_ne_top_of_realizesOnOpen [Infinite k]
    (A B : Matrix (Fin 3) (Fin 3) (Polynomial k)) (hB : ∀ a b, B a b ≠ 0)
    (h : RealizesOnOpen A B) :
    IntermediateField.adjoin k (Set.range fun q : Fin 3 × Fin 3 ↦ ratMatrix A B q.1 q.2) ≠ ⊤ :=
  adjoin_ne_top_of_realizes (algebraicIndependent_coord k) (realizes_of_realizesOnOpen A B hB h)

/-- **Pointwise constancy in characteristic zero**, for an arbitrary 3×3 generator: every
numerator is a constant multiple of its denominator. -/
theorem eq_C_mul_of_realizesOnOpen [CharZero k] (A B : Matrix (Fin 3) (Fin 3) (Polynomial k))
    (hB : ∀ a b, B a b ≠ 0) (h : RealizesOnOpen A B) (a b : Fin 3) :
    ∃ c : k, A a b = Polynomial.C c * B a b := by
  obtain ⟨c, hc⟩ := eq_C_of_realizes (algebraicIndependent_coord k)
    (realizes_of_realizesOnOpen A B hB h) a b
  refine ⟨c, RatFunc.algebraMap_injective k ?_⟩
  have hBι : algebraMap (Polynomial k) (RatFunc k) (B a b) ≠ 0 := fun h0 ↦
    hB a b (RatFunc.algebraMap_injective k (h0.trans (map_zero _).symm))
  have hc' : algebraMap (Polynomial k) (RatFunc k) (A a b) /
      algebraMap (Polynomial k) (RatFunc k) (B a b) = RatFunc.C c := hc
  rw [map_mul, RatFunc.algebraMap_C, ← hc', div_mul_cancel₀ _ hBι]

/-- **Local-existence control.** The identity matrix satisfies the pointwise hypothesis. -/
theorem realizesOnOpen_one :
    RealizesOnOpen (k := k) 1 (fun _ _ ↦ 1) := by
  refine ⟨1, one_ne_zero, fun p _ _ ↦ ?_⟩
  have e : ∀ g : k, pointMatrix (1 : Matrix (Fin 3) (Fin 3) (Polynomial k)) (fun _ _ ↦ 1) g =
      shapeA ![1, 0, 0, 1, 1] := by
    intro g
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pointMatrix, shapeA]
  unfold LocalEquation
  simp only [e]
  exact (localEquation_shapeA_iff _ _ _ _ _ _ _ _).mpr (by simp [CorrA])

end TranslationPointwise

section TranslationShapes

open CoordinatewiseGenericShapeA

variable {k : Type*} [Field k] {ι : Type*}

/-- The family of rational functions with numerators `A` and denominators `B`. -/
noncomputable def ratFam (A B : ι → Polynomial k) : ι → RatFunc k :=
  fun i ↦ algebraMap (Polynomial k) (RatFunc k) (A i) /
    algebraMap (Polynomial k) (RatFunc k) (B i)

/-- The entries `Aᵢ / Bᵢ` at a label in `k`. -/
def ent (A B : ι → Polynomial k) (g : k) : ι → k :=
  fun i ↦ (A i).eval g / (B i).eval g

/-- No denominator of the family vanishes at any of the eight labels of the input `p`. -/
def FamDefined (B : ι → Polynomial k) (p : Fin 4 → k) : Prop :=
  ∀ i j, (B i).eval (p j) ≠ 0 ∧ (B i).eval (p j + 1) ≠ 0

/-- For a finite family of nonzero denominators, all eight blocks are defined at the points of a
nonempty principal open subset of `k⁴`. -/
theorem generically_famDefined [Fintype ι] (B : ι → Polynomial k) (hB : ∀ i, B i ≠ 0) :
    Generically fun p : Fin 4 → k ↦ FamDefined B p := by
  have hξ := algebraicIndependent_coord k
  exact Generically.forall_fintype fun i ↦ Generically.forall_fintype fun j ↦
    (generically_eval_ne_zero (k := k) (hξ.transcendental j) (γ := fun p ↦ p j)
      (fun p ↦ (hasValue_coord p j).1) (B i) (hB i)).and
    (generically_eval_ne_zero (k := k) (transcendental_add_one (hξ.transcendental j))
      (γ := fun p ↦ p j + 1) (fun p ↦ (hasValue_coord p j).2) (B i) (hB i))

/-- **The common domain is nonempty**, for a family of any shape: over an infinite field, for
every nonzero polynomial `D` there is an input with `D ≠ 0` at which all eight blocks are
defined. -/
theorem exists_famDefined [Infinite k] [Fintype ι] (B : ι → Polynomial k) (hB : ∀ i, B i ≠ 0)
    {D : MvPolynomial (Fin 4) k} (hD : D ≠ 0) :
    ∃ p : Fin 4 → k, MvPolynomial.eval p D ≠ 0 ∧ FamDefined B p :=
  (generically_famDefined B hB).exists_point hD

/-- The pointwise hypothesis for a shape-B family of fractions `Aᵢ / Bᵢ`. -/
def RealizesBOnOpen (A B : Fin 5 → Polynomial k) : Prop :=
  ∃ D : MvPolynomial (Fin 4) k, D ≠ 0 ∧ ∀ p : Fin 4 → k, MvPolynomial.eval p D ≠ 0 →
    FamDefined B p → LocalEquation (fun g ↦ shapeB (ent A B g)) (p 0) (p 1) (p 2) (p 3)
      (p 0 + 1) (p 1 + 1) (p 2 + 1) (p 3 + 1)

/-- The pointwise hypothesis for a shape-C family of fractions `Aᵢ / Bᵢ`. -/
def RealizesCOnOpen (A B : Fin 4 → Polynomial k) : Prop :=
  ∃ D : MvPolynomial (Fin 4) k, D ≠ 0 ∧ ∀ p : Fin 4 → k, MvPolynomial.eval p D ≠ 0 →
    FamDefined B p → LocalEquation (fun g ↦ shapeC (ent A B g)) (p 0) (p 1) (p 2) (p 3)
      (p 0 + 1) (p 1 + 1) (p 2 + 1) (p 3 + 1)

/-- The pointwise hypothesis for a shape-D family of fractions `Aᵢ / Bᵢ`. -/
def RealizesDOnOpen (A B : Fin 3 → Polynomial k) : Prop :=
  ∃ D : MvPolynomial (Fin 4) k, D ≠ 0 ∧ ∀ p : Fin 4 → k, MvPolynomial.eval p D ≠ 0 →
    FamDefined B p → LocalEquation (fun g ↦ shapeD (ent A B g)) (p 0) (p 1) (p 2) (p 3)
      (p 0 + 1) (p 1 + 1) (p 2 + 1) (p 3 + 1)

/-- The denominators of a shape-B family, completed by `1` off the support. -/
noncomputable def denB (B : Fin 5 → Polynomial k) : Matrix (Fin 3) (Fin 3) (Polynomial k) :=
  !![B 0, B 1, 1; B 2, B 3, B 4; 1, 1, 1]

/-- The denominators of a shape-C family, completed by `1` off the support. -/
noncomputable def denC (B : Fin 4 → Polynomial k) : Matrix (Fin 3) (Fin 3) (Polynomial k) :=
  !![1, B 0, 1; B 1, 1, B 2; 1, B 3, 1]

/-- The denominators of a shape-D family, completed by `1` off the support. -/
noncomputable def denD (B : Fin 3 → Polynomial k) : Matrix (Fin 3) (Fin 3) (Polynomial k) :=
  !![1, 1, 1; B 0, 1, 1; 1, B 1, B 2]

theorem ratMatrix_shapeB (A B : Fin 5 → Polynomial k) :
    ratMatrix (shapeB A) (denB B) = shapeB (ratFam A B) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [ratMatrix, shapeB, denB, ratFam]

theorem ratMatrix_shapeC (A B : Fin 4 → Polynomial k) :
    ratMatrix (shapeC A) (denC B) = shapeC (ratFam A B) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [ratMatrix, shapeC, denC, ratFam]

theorem ratMatrix_shapeD (A B : Fin 3 → Polynomial k) :
    ratMatrix (shapeD A) (denD B) = shapeD (ratFam A B) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [ratMatrix, shapeD, denD, ratFam]

theorem pointMatrix_shapeB (A B : Fin 5 → Polynomial k) (g : k) :
    pointMatrix (shapeB A) (denB B) g = shapeB (ent A B g) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pointMatrix, shapeB, denB, ent]

theorem pointMatrix_shapeC (A B : Fin 4 → Polynomial k) (g : k) :
    pointMatrix (shapeC A) (denC B) g = shapeC (ent A B g) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pointMatrix, shapeC, denC, ent]

theorem pointMatrix_shapeD (A B : Fin 3 → Polynomial k) (g : k) :
    pointMatrix (shapeD A) (denD B) g = shapeD (ent A B g) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pointMatrix, shapeD, denD, ent]

theorem denB_ne_zero {B : Fin 5 → Polynomial k} (hB : ∀ i, B i ≠ 0) (a b : Fin 3) :
    denB B a b ≠ 0 := by
  fin_cases a <;> fin_cases b <;> simp [denB, hB]

theorem denC_ne_zero {B : Fin 4 → Polynomial k} (hB : ∀ i, B i ≠ 0) (a b : Fin 3) :
    denC B a b ≠ 0 := by
  fin_cases a <;> fin_cases b <;> simp [denC, hB]

theorem denD_ne_zero {B : Fin 3 → Polynomial k} (hB : ∀ i, B i ≠ 0) (a b : Fin 3) :
    denD B a b ≠ 0 := by
  fin_cases a <;> fin_cases b <;> simp [denD, hB]

/-- **Shape B, from points to rational functions.** -/
theorem realizesB_of_realizesBOnOpen [Infinite k] (A B : Fin 5 → Polynomial k)
    (hB : ∀ i, B i ≠ 0) (h : RealizesBOnOpen A B) : RealizesB (ratFam A B) (coord k) := by
  rw [realizesB_iff_realizes, ← ratMatrix_shapeB]
  refine realizes_of_realizesOnOpen _ _ (denB_ne_zero hB) ?_
  obtain ⟨D, hD, H⟩ := h
  refine ⟨D, hD, fun p hp hdef ↦ ?_⟩
  have hfam : FamDefined B p := by
    intro i j
    fin_cases i
    exacts [hdef 0 0 j, hdef 0 1 j, hdef 1 0 j, hdef 1 1 j, hdef 1 2 j]
  have e : pointMatrix (shapeB A) (denB B) = fun g ↦ shapeB (ent A B g) :=
    funext (pointMatrix_shapeB A B)
  rw [e]
  exact H p hp hfam

/-- **Shape C, from points to rational functions.** -/
theorem realizesC_of_realizesCOnOpen [Infinite k] (A B : Fin 4 → Polynomial k)
    (hB : ∀ i, B i ≠ 0) (h : RealizesCOnOpen A B) : RealizesC (ratFam A B) (coord k) := by
  rw [realizesC_iff_realizes, ← ratMatrix_shapeC]
  refine realizes_of_realizesOnOpen _ _ (denC_ne_zero hB) ?_
  obtain ⟨D, hD, H⟩ := h
  refine ⟨D, hD, fun p hp hdef ↦ ?_⟩
  have hfam : FamDefined B p := by
    intro i j
    fin_cases i
    exacts [hdef 0 1 j, hdef 1 0 j, hdef 1 2 j, hdef 2 1 j]
  have e : pointMatrix (shapeC A) (denC B) = fun g ↦ shapeC (ent A B g) :=
    funext (pointMatrix_shapeC A B)
  rw [e]
  exact H p hp hfam

/-- **Shape D, from points to rational functions.** -/
theorem realizesD_of_realizesDOnOpen [Infinite k] (A B : Fin 3 → Polynomial k)
    (hB : ∀ i, B i ≠ 0) (h : RealizesDOnOpen A B) : RealizesD (ratFam A B) (coord k) := by
  rw [realizesD_iff_realizes, ← ratMatrix_shapeD]
  refine realizes_of_realizesOnOpen _ _ (denD_ne_zero hB) ?_
  obtain ⟨D, hD, H⟩ := h
  refine ⟨D, hD, fun p hp hdef ↦ ?_⟩
  have hfam : FamDefined B p := by
    intro i j
    fin_cases i
    exacts [hdef 1 0 j, hdef 2 1 j, hdef 2 2 j]
  have e : pointMatrix (shapeD A) (denD B) = fun g ↦ shapeD (ent A B g) :=
    funext (pointMatrix_shapeD A B)
  rw [e]
  exact H p hp hfam

/-- **Pointwise obstruction for shapes B, C and D.** Over every infinite field, the entries of a
family of fractions of shape B, C or D satisfying the local equation of the translation map on
a nonempty Zariski-open set of inputs have period one, hence do not generate `k(T)`. -/
theorem period_one_of_realizesBCDOnOpen [Infinite k] :
    (∀ A B : Fin 5 → Polynomial k, (∀ i, B i ≠ 0) → RealizesBOnOpen A B →
      ∀ i, shift 1 (ratFam A B i) = ratFam A B i) ∧
    (∀ A B : Fin 4 → Polynomial k, (∀ i, B i ≠ 0) → RealizesCOnOpen A B →
      ∀ i, shift 1 (ratFam A B i) = ratFam A B i) ∧
    ∀ A B : Fin 3 → Polynomial k, (∀ i, B i ≠ 0) → RealizesDOnOpen A B →
      ∀ i, shift 1 (ratFam A B i) = ratFam A B i := by
  have hξ := algebraicIndependent_coord k
  exact ⟨fun A B hB h ↦ period_one_of_realizesB hξ (realizesB_of_realizesBOnOpen A B hB h),
    fun A B hB h ↦ period_one_of_realizesC hξ (realizesC_of_realizesCOnOpen A B hB h),
    fun A B hB h ↦ period_one_of_realizesD hξ (realizesD_of_realizesDOnOpen A B hB h)⟩

end TranslationShapes

namespace SelectedD

open MvPolynomial
open SelectedDGenericShapeA

variable {k : Type*} [Field k]

theorem matHasValue_shapeB {p : Fin 4 × Fin 3 → k} {x : Fin 5 → InputField k} {x' : Fin 5 → k}
    (h : ∀ i, HasValue p (x i) (x' i)) : MatHasValue p (shapeB x) (shapeB x') := by
  intro a b
  fin_cases a <;> fin_cases b <;> first | exact h _ | exact hasValue_zero

theorem matHasValue_shapeC {p : Fin 4 × Fin 3 → k} {x : Fin 4 → InputField k} {x' : Fin 4 → k}
    (h : ∀ i, HasValue p (x i) (x' i)) : MatHasValue p (shapeC x) (shapeC x') := by
  intro a b
  fin_cases a <;> fin_cases b <;> first | exact h _ | exact hasValue_zero

theorem generatorB_of_indep {Ω : Type*} [Field Ω] [Algebra k Ω] {g : Fin 3 → Ω}
    (hg : AlgebraicIndependent k g) (f : Fin 5 → LabelField k) :
    generatorB f g = shapeB fun i ↦ subst g hg (f i) := by
  unfold generatorB
  congr 1
  funext i
  exact ev_of_indep hg _

theorem generatorC_of_indep {Ω : Type*} [Field Ω] [Algebra k Ω] {g : Fin 3 → Ω}
    (hg : AlgebraicIndependent k g) (f : Fin 4 → LabelField k) :
    generatorC f g = shapeC fun i ↦ subst g hg (f i) := by
  unfold generatorC
  congr 1
  funext i
  exact ev_of_indep hg _

/-- The shape-B generator with entries `Aᵢ / Bᵢ`, at a label with coordinates in `k`. -/
def pointGeneratorB (A B : Fin 5 → MvPolynomial (Fin 3) k) (g : Fin 3 → k) :
    Matrix (Fin 3) (Fin 3) k :=
  shapeB (entries A B g)

/-- The shape-B local equation of the selected D map holds at the points of a nonempty
principal open subset of `k¹²` which lie in the original chart and at which all eight blocks are
defined. -/
def RealizesBOnOpen (A B : Fin 5 → MvPolynomial (Fin 3) k) : Prop :=
  ∃ D : MvPolynomial (Fin 4 × Fin 3) k, D ≠ 0 ∧ ∀ p, eval p D ≠ 0 →
    SelectedDSlaving.Regular (inputOf p) → BlocksDefined B (inputOf p) →
    LocalEquation (pointGeneratorB A B) (inputOf p).1 (inputOf p).2.1 (inputOf p).2.2.1
      (inputOf p).2.2.2 (SelectedDSlaving.map (inputOf p)).1
      (SelectedDSlaving.map (inputOf p)).2.1 (SelectedDSlaving.map (inputOf p)).2.2.1
      (SelectedDSlaving.map (inputOf p)).2.2.2

theorem generically_regular :
    Generically fun p : Fin 4 × Fin 3 → k ↦ SelectedDSlaving.Regular (inputOf p) := by
  refine ⟨X (1, 1) * X (1, 2) * X (2, 2),
    mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) (X_ne_zero _), fun p hp ↦ ?_⟩
  simp only [map_mul, eval_X] at hp
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hp),
    right_ne_zero_of_mul (left_ne_zero_of_mul hp), right_ne_zero_of_mul hp⟩

/-- **Shape B, from points to rational functions.** Over an infinite field, if the shape-B local
equation of the selected D map holds at the points of a nonempty principal open subset of
`k¹²` where it is defined, then it holds as an identity of rational functions of the twelve
input coordinates. -/
theorem realizesBAt_of_realizesBOnOpen [Infinite k] (A B : Fin 5 → MvPolynomial (Fin 3) k)
    (hB : ∀ i, B i ≠ 0) (h : RealizesBOnOpen A B) :
    RealizesBAt (ratFamily A B) (genericInput k) := by
  have hq := generic_genericInput k
  obtain ⟨D, hD, H⟩ := h
  have hreg := generically_regular (k := k)
  have hlab := hreg.mono fun p hp ↦ hasValue_labels p hp
  have Lx := generically_label hq.labels.1 (hlab.mono fun p hp ↦ hp.1) A B hB
  have Ly := generically_label hq.labels.2.1 (hlab.mono fun p hp ↦ hp.2.1) A B hB
  have Lz := generically_label hq.labels.2.2.1 (hlab.mono fun p hp ↦ hp.2.2.1) A B hB
  have Lt := generically_label hq.labels.2.2.2.1 (hlab.mono fun p hp ↦ hp.2.2.2.1) A B hB
  have Lv := generically_label hq.labels.2.2.2.2.2.1
    (hlab.mono fun p hp ↦ hp.2.2.2.2.1) A B hB
  have Lw := generically_label hq.labels.2.2.2.2.2.2.1
    (hlab.mono fun p hp ↦ hp.2.2.2.2.2.1) A B hB
  have Lr := generically_label hq.labels.2.2.2.2.2.2.2
    (hlab.mono fun p hp ↦ hp.2.2.2.2.2.2) A B hB
  have hD' : Generically fun p : Fin 4 × Fin 3 → k ↦ eval p D ≠ 0 := ⟨D, hD, fun _ hp ↦ hp⟩
  unfold RealizesBAt LocalEquation
  rw [generatorB_of_indep hq.labels.1, generatorB_of_indep hq.labels.2.1,
    generatorB_of_indep hq.labels.2.2.1, generatorB_of_indep hq.labels.2.2.2.1,
    generatorB_of_indep hq.labels.2.2.2.2.1, generatorB_of_indep hq.labels.2.2.2.2.2.1,
    generatorB_of_indep hq.labels.2.2.2.2.2.2.1, generatorB_of_indep hq.labels.2.2.2.2.2.2.2]
  refine embEq_of_generically
    (X' := fun p ↦ pointGeneratorB A B (inputOf p).1)
    (Y' := fun p ↦ pointGeneratorB A B (inputOf p).2.1)
    (Z' := fun p ↦ pointGeneratorB A B (inputOf p).2.2.1)
    (T' := fun p ↦ pointGeneratorB A B (inputOf p).2.2.2)
    (U' := fun p ↦ pointGeneratorB A B (SelectedDSlaving.map (inputOf p)).1)
    (V' := fun p ↦ pointGeneratorB A B (SelectedDSlaving.map (inputOf p)).2.1)
    (W' := fun p ↦ pointGeneratorB A B (SelectedDSlaving.map (inputOf p)).2.2.1)
    (S' := fun p ↦ pointGeneratorB A B (SelectedDSlaving.map (inputOf p)).2.2.2)
    (((((((((hD'.and hreg).and Lx).and Ly).and Lz).and Lt).and Lv).and Lw).and Lr).mono ?_)
  rintro p ⟨⟨⟨⟨⟨⟨⟨⟨hDp, hregp⟩, hBx, hx⟩, hBy, hy⟩, hBz, hz⟩, hBt, ht⟩, hBv, hv⟩, hBw, hw⟩,
    hBr, hr⟩
  exact ⟨matHasValue_shapeB hx, matHasValue_shapeB hy, matHasValue_shapeB hz,
    matHasValue_shapeB ht, matHasValue_shapeB hx, matHasValue_shapeB hv, matHasValue_shapeB hw,
    matHasValue_shapeB hr, H p hDp hregp ⟨hBx, hBy, hBz, hBt, hBv, hBw, hBr⟩⟩

/-- **Shape B, pointwise obstruction.** Over an infinite field, a shape-B family of rational
functions satisfying the selected D local equation on a nonempty Zariski-open set of inputs is
not birational onto its image, and its entries generate a field of transcendence degree at most
two. -/
theorem adjoin_ne_top_of_realizesBOnOpen [Infinite k] (A B : Fin 5 → MvPolynomial (Fin 3) k)
    (hB : ∀ i, B i ≠ 0) (h : RealizesBOnOpen A B) :
    IntermediateField.adjoin k (Set.range (ratFamily A B)) ≠ ⊤ :=
  adjoin_ne_top_of_realizesBAt (generic_genericInput k) (realizesBAt_of_realizesBOnOpen A B hB h)

/-- The original chart and the definedness of all eight blocks hold at the points of a nonempty
principal open subset of `k¹²`. -/
theorem generically_blocksDefined (B : Fin 5 → MvPolynomial (Fin 3) k) (hB : ∀ i, B i ≠ 0) :
    Generically fun p : Fin 4 × Fin 3 → k ↦
      SelectedDSlaving.Regular (inputOf p) ∧ BlocksDefined B (inputOf p) := by
  have hq := generic_genericInput k
  have hreg := generically_regular (k := k)
  have hlab := hreg.mono fun p hp ↦ hasValue_labels p hp
  have Lx := generically_label hq.labels.1 (hlab.mono fun p hp ↦ hp.1) B B hB
  have Ly := generically_label hq.labels.2.1 (hlab.mono fun p hp ↦ hp.2.1) B B hB
  have Lz := generically_label hq.labels.2.2.1 (hlab.mono fun p hp ↦ hp.2.2.1) B B hB
  have Lt := generically_label hq.labels.2.2.2.1 (hlab.mono fun p hp ↦ hp.2.2.2.1) B B hB
  have Lv := generically_label hq.labels.2.2.2.2.2.1
    (hlab.mono fun p hp ↦ hp.2.2.2.2.1) B B hB
  have Lw := generically_label hq.labels.2.2.2.2.2.2.1
    (hlab.mono fun p hp ↦ hp.2.2.2.2.2.1) B B hB
  have Lr := generically_label hq.labels.2.2.2.2.2.2.2
    (hlab.mono fun p hp ↦ hp.2.2.2.2.2.2) B B hB
  refine (((((((hreg.and Lx).and Ly).and Lz).and Lt).and Lv).and Lw).and Lr).mono ?_
  rintro p ⟨⟨⟨⟨⟨⟨⟨hregp, hBx, -⟩, hBy, -⟩, hBz, -⟩, hBt, -⟩, hBv, -⟩, hBw, -⟩, hBr, -⟩
  exact ⟨hregp, hBx, hBy, hBz, hBt, hBv, hBw, hBr⟩

/-- **The common domain is nonempty**, for the selected D map and five denominators. Over an
infinite field, for every nonzero polynomial `D` there is an input of the original chart with
`D ≠ 0` at which all eight blocks are defined. This applies to shape A
(`SelectedDGenericShapeA.RealizesOnOpen`) and to shape B. -/
theorem exists_domain_point [Infinite k] (B : Fin 5 → MvPolynomial (Fin 3) k)
    (hB : ∀ i, B i ≠ 0) {D : MvPolynomial (Fin 4 × Fin 3) k} (hD : D ≠ 0) :
    ∃ p : Fin 4 × Fin 3 → k, eval p D ≠ 0 ∧
      SelectedDSlaving.Regular (inputOf p) ∧ BlocksDefined B (inputOf p) :=
  CoordinatewiseGenericShapeA.Generically.exists_point (generically_blocksDefined B hB) hD

/-- The rational shape-C family with numerators `A` and denominators `B`. -/
noncomputable def ratFamilyC (A B : Fin 4 → MvPolynomial (Fin 3) k) : Fin 4 → LabelField k :=
  fun i ↦ algebraMap (MvPolynomial (Fin 3) k) (LabelField k) (A i) /
    algebraMap (MvPolynomial (Fin 3) k) (LabelField k) (B i)

/-- The four entries `Aᵢ / Bᵢ` at a label with coordinates in `k`. -/
def entriesC (A B : Fin 4 → MvPolynomial (Fin 3) k) (g : Fin 3 → k) : Fin 4 → k :=
  fun i ↦ eval g (A i) / eval g (B i)

/-- The shape-C generator with entries `Aᵢ / Bᵢ`, at a label with coordinates in `k`. -/
def pointGeneratorC (A B : Fin 4 → MvPolynomial (Fin 3) k) (g : Fin 3 → k) :
    Matrix (Fin 3) (Fin 3) k :=
  shapeC (entriesC A B g)

/-- No denominator of a shape-C family vanishes at any input or output label. -/
def BlocksDefinedC (B : Fin 4 → MvPolynomial (Fin 3) k) (q : Quadruple (Fin 3 → k)) : Prop :=
  (∀ i, eval q.1 (B i) ≠ 0) ∧ (∀ i, eval q.2.1 (B i) ≠ 0) ∧ (∀ i, eval q.2.2.1 (B i) ≠ 0) ∧
  (∀ i, eval q.2.2.2 (B i) ≠ 0) ∧ (∀ i, eval (SelectedDSlaving.map q).2.1 (B i) ≠ 0) ∧
  (∀ i, eval (SelectedDSlaving.map q).2.2.1 (B i) ≠ 0) ∧
  (∀ i, eval (SelectedDSlaving.map q).2.2.2 (B i) ≠ 0)

/-- The shape-C local equation of the selected D map holds at the points of a nonempty
principal open subset of `k¹²` which lie in the original chart and at which all eight blocks are
defined. -/
def RealizesCOnOpen (A B : Fin 4 → MvPolynomial (Fin 3) k) : Prop :=
  ∃ D : MvPolynomial (Fin 4 × Fin 3) k, D ≠ 0 ∧ ∀ p, eval p D ≠ 0 →
    SelectedDSlaving.Regular (inputOf p) → BlocksDefinedC B (inputOf p) →
    LocalEquation (pointGeneratorC A B) (inputOf p).1 (inputOf p).2.1 (inputOf p).2.2.1
      (inputOf p).2.2.2 (SelectedDSlaving.map (inputOf p)).1
      (SelectedDSlaving.map (inputOf p)).2.1 (SelectedDSlaving.map (inputOf p)).2.2.1
      (SelectedDSlaving.map (inputOf p)).2.2.2

/-- The four-entry version of `SelectedDGenericShapeA.generically_label`. -/
theorem generically_labelC {g : Fin 3 → InputField k} (hgi : AlgebraicIndependent k g)
    {γ : (Fin 4 × Fin 3 → k) → Fin 3 → k}
    (hg : Generically fun p ↦ ∀ l, HasValue p (g l) (γ p l))
    (A B : Fin 4 → MvPolynomial (Fin 3) k) (hB : ∀ i, B i ≠ 0) :
    Generically fun p ↦ (∀ i, eval (γ p) (B i) ≠ 0) ∧
      ∀ i, HasValue p (subst g hgi (ratFamilyC A B i)) (entriesC A B (γ p) i) := by
  have hne : ∀ i, Generically fun p ↦ ∃ c, HasValue p (aeval g (B i)) c ∧ c ≠ 0 := fun i ↦
    Generically.hasValue_ne_zero fun h0 ↦ hB i (hgi (h0.trans (map_zero _).symm))
  refine (hg.and (Generically.forall_fintype hne)).mono ?_
  rintro p ⟨hgp, hBp⟩
  have hBne : ∀ i, eval (γ p) (B i) ≠ 0 := by
    intro i
    obtain ⟨c, hc, hc0⟩ := hBp i
    rw [(hasValue_aeval hgp (B i)).unique hc]
    exact hc0
  refine ⟨hBne, fun i ↦ ?_⟩
  rw [ratFamilyC, map_div₀, subst_algebraMap, subst_algebraMap]
  exact (hasValue_aeval hgp (A i)).div (hasValue_aeval hgp (B i)) (hBne i)

/-- **Shape C, from points to rational functions.** Over an infinite field, if the shape-C local
equation of the selected D map holds at the points of a nonempty principal open subset of
`k¹²` where it is defined, then it holds as an identity of rational functions of the twelve
input coordinates. -/
theorem realizesCAt_of_realizesCOnOpen [Infinite k] (A B : Fin 4 → MvPolynomial (Fin 3) k)
    (hB : ∀ i, B i ≠ 0) (h : RealizesCOnOpen A B) :
    RealizesCAt (ratFamilyC A B) (genericInput k) := by
  have hq := generic_genericInput k
  obtain ⟨D, hD, H⟩ := h
  have hreg := generically_regular (k := k)
  have hlab := hreg.mono fun p hp ↦ hasValue_labels p hp
  have Lx := generically_labelC hq.labels.1 (hlab.mono fun p hp ↦ hp.1) A B hB
  have Ly := generically_labelC hq.labels.2.1 (hlab.mono fun p hp ↦ hp.2.1) A B hB
  have Lz := generically_labelC hq.labels.2.2.1 (hlab.mono fun p hp ↦ hp.2.2.1) A B hB
  have Lt := generically_labelC hq.labels.2.2.2.1 (hlab.mono fun p hp ↦ hp.2.2.2.1) A B hB
  have Lv := generically_labelC hq.labels.2.2.2.2.2.1
    (hlab.mono fun p hp ↦ hp.2.2.2.2.1) A B hB
  have Lw := generically_labelC hq.labels.2.2.2.2.2.2.1
    (hlab.mono fun p hp ↦ hp.2.2.2.2.2.1) A B hB
  have Lr := generically_labelC hq.labels.2.2.2.2.2.2.2
    (hlab.mono fun p hp ↦ hp.2.2.2.2.2.2) A B hB
  have hD' : Generically fun p : Fin 4 × Fin 3 → k ↦ eval p D ≠ 0 := ⟨D, hD, fun _ hp ↦ hp⟩
  unfold RealizesCAt LocalEquation
  rw [generatorC_of_indep hq.labels.1, generatorC_of_indep hq.labels.2.1,
    generatorC_of_indep hq.labels.2.2.1, generatorC_of_indep hq.labels.2.2.2.1,
    generatorC_of_indep hq.labels.2.2.2.2.1, generatorC_of_indep hq.labels.2.2.2.2.2.1,
    generatorC_of_indep hq.labels.2.2.2.2.2.2.1, generatorC_of_indep hq.labels.2.2.2.2.2.2.2]
  refine embEq_of_generically
    (X' := fun p ↦ pointGeneratorC A B (inputOf p).1)
    (Y' := fun p ↦ pointGeneratorC A B (inputOf p).2.1)
    (Z' := fun p ↦ pointGeneratorC A B (inputOf p).2.2.1)
    (T' := fun p ↦ pointGeneratorC A B (inputOf p).2.2.2)
    (U' := fun p ↦ pointGeneratorC A B (SelectedDSlaving.map (inputOf p)).1)
    (V' := fun p ↦ pointGeneratorC A B (SelectedDSlaving.map (inputOf p)).2.1)
    (W' := fun p ↦ pointGeneratorC A B (SelectedDSlaving.map (inputOf p)).2.2.1)
    (S' := fun p ↦ pointGeneratorC A B (SelectedDSlaving.map (inputOf p)).2.2.2)
    (((((((((hD'.and hreg).and Lx).and Ly).and Lz).and Lt).and Lv).and Lw).and Lr).mono ?_)
  rintro p ⟨⟨⟨⟨⟨⟨⟨⟨hDp, hregp⟩, hBx, hx⟩, hBy, hy⟩, hBz, hz⟩, hBt, ht⟩, hBv, hv⟩, hBw, hw⟩,
    hBr, hr⟩
  exact ⟨matHasValue_shapeC hx, matHasValue_shapeC hy, matHasValue_shapeC hz,
    matHasValue_shapeC ht, matHasValue_shapeC hx, matHasValue_shapeC hv, matHasValue_shapeC hw,
    matHasValue_shapeC hr, H p hDp hregp ⟨hBx, hBy, hBz, hBt, hBv, hBw, hBr⟩⟩

/-- **Shape C, pointwise obstruction.** Over an infinite field, no entry of a shape-C family of
rational functions satisfying the selected D local equation on a nonempty Zariski-open set of
inputs involves the third label coordinate; in particular the family is not birational. -/
theorem coordFree_of_realizesCOnOpen [Infinite k] (A B : Fin 4 → MvPolynomial (Fin 3) k)
    (hB : ∀ i, B i ≠ 0) (h : RealizesCOnOpen A B) : ∀ i, ratFamilyC A B i ∈ CoordFree k 2 :=
  coordFree_of_realizesCAt (generic_genericInput k) (realizesCAt_of_realizesCOnOpen A B hB h)

theorem adjoin_ne_top_of_realizesCOnOpen [Infinite k] (A B : Fin 4 → MvPolynomial (Fin 3) k)
    (hB : ∀ i, B i ≠ 0) (h : RealizesCOnOpen A B) :
    IntermediateField.adjoin k (Set.range (ratFamilyC A B)) ≠ ⊤ :=
  adjoin_ne_top_of_realizesCAt (generic_genericInput k) (realizesCAt_of_realizesCOnOpen A B hB h)

/-- The original chart and the definedness of all eight blocks of a shape-C family hold at the
points of a nonempty principal open subset of `k¹²`. -/
theorem generically_blocksDefinedC (B : Fin 4 → MvPolynomial (Fin 3) k) (hB : ∀ i, B i ≠ 0) :
    Generically fun p : Fin 4 × Fin 3 → k ↦
      SelectedDSlaving.Regular (inputOf p) ∧ BlocksDefinedC B (inputOf p) := by
  have hq := generic_genericInput k
  have hreg := generically_regular (k := k)
  have hlab := hreg.mono fun p hp ↦ hasValue_labels p hp
  have Lx := generically_labelC hq.labels.1 (hlab.mono fun p hp ↦ hp.1) B B hB
  have Ly := generically_labelC hq.labels.2.1 (hlab.mono fun p hp ↦ hp.2.1) B B hB
  have Lz := generically_labelC hq.labels.2.2.1 (hlab.mono fun p hp ↦ hp.2.2.1) B B hB
  have Lt := generically_labelC hq.labels.2.2.2.1 (hlab.mono fun p hp ↦ hp.2.2.2.1) B B hB
  have Lv := generically_labelC hq.labels.2.2.2.2.2.1
    (hlab.mono fun p hp ↦ hp.2.2.2.2.1) B B hB
  have Lw := generically_labelC hq.labels.2.2.2.2.2.2.1
    (hlab.mono fun p hp ↦ hp.2.2.2.2.2.1) B B hB
  have Lr := generically_labelC hq.labels.2.2.2.2.2.2.2
    (hlab.mono fun p hp ↦ hp.2.2.2.2.2.2) B B hB
  refine (((((((hreg.and Lx).and Ly).and Lz).and Lt).and Lv).and Lw).and Lr).mono ?_
  rintro p ⟨⟨⟨⟨⟨⟨⟨hregp, hBx, -⟩, hBy, -⟩, hBz, -⟩, hBt, -⟩, hBv, -⟩, hBw, -⟩, hBr, -⟩
  exact ⟨hregp, hBx, hBy, hBz, hBt, hBv, hBw, hBr⟩

/-- **The common domain is nonempty**, for the selected D map and a shape-C family. -/
theorem exists_domain_pointC [Infinite k] (B : Fin 4 → MvPolynomial (Fin 3) k)
    (hB : ∀ i, B i ≠ 0) {D : MvPolynomial (Fin 4 × Fin 3) k} (hD : D ≠ 0) :
    ∃ p : Fin 4 × Fin 3 → k, eval p D ≠ 0 ∧
      SelectedDSlaving.Regular (inputOf p) ∧ BlocksDefinedC B (inputOf p) :=
  CoordinatewiseGenericShapeA.Generically.exists_point (generically_blocksDefinedC B hB) hD

/-- **Shape D, pointwise.** The tautological shape-D family satisfies the local equation of the
selected D map at every input of the original chart, and it is injective: this is the existing
`SelectedDSlaving.localEquation`. -/
theorem shapeD_pointwise :
    Function.Injective (shapeD : (Fin 3 → k) → Matrix (Fin 3) (Fin 3) k) ∧
    ∀ q : Quadruple (Fin 3 → k), SelectedDSlaving.Regular q →
      LocalEquation shapeD q.1 q.2.1 q.2.2.1 q.2.2.2 (SelectedDSlaving.map q).1
        (SelectedDSlaving.map q).2.1 (SelectedDSlaving.map q).2.2.1
        (SelectedDSlaving.map q).2.2.2 := by
  refine ⟨fun x y h ↦ ?_, fun q hq ↦ SelectedDSlaving.localEquation q hq⟩
  funext i
  fin_cases i
  · exact congrFun (congrFun h 1) 0
  · exact congrFun (congrFun h 2) 1
  · exact congrFun (congrFun h 2) 2

end SelectedD

end IntegrableSystems.Simplex.GenericOtherShapes
