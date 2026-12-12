module

public import IntegrableSystems.Simplex.OP4FiniteFields.StructuralObstructions

/-!
# Kernel-checked refutation certificates for `GL₂(ZMod 3)`

This file defines the 48 elements of `GL₂(ZMod 3)` using a lightweight 3-constructor inductive
`F3` (for millisecond kernel reduction without unfolding `ZMod.commRing`), a sound refutation-tree
checker `RefTree` / `checkTree`, and the compact kernel-checked certificates used by `ZModThree.lean`
to prove `FiniteInclusionClaim (ZMod 3)`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.OP4FiniteFields

open GroupTetrahedronMaps RefactorizationPrinciple
open TrackT TrackT.LaxEmbeddingBridge TGL2Finite

namespace ZModThree

/-- Lightweight 3-element field carrier for fast kernel reduction. -/
inductive F3 where
  | z0 | z1 | z2
  deriving DecidableEq, BEq

instance : LawfulBEq F3 where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h
  rfl {a} := by cases a <;> rfl

namespace F3

def toZMod : F3 → ZMod 3
  | z0 => 0
  | z1 => 1
  | z2 => 2

def ofZMod (x : ZMod 3) : F3 :=
  match x.val with
  | 0 => z0
  | 1 => z1
  | _ => z2

def add : F3 → F3 → F3
  | z0, y => y
  | x, z0 => x
  | z1, z1 => z2
  | z1, z2 => z0
  | z2, z1 => z0
  | z2, z2 => z1

def mul : F3 → F3 → F3
  | z0, _ => z0
  | _, z0 => z0
  | z1, y => y
  | x, z1 => x
  | z2, z2 => z1

theorem toZMod_ofZMod (x : ZMod 3) : toZMod (ofZMod x) = x := by
  fin_cases x <;> rfl

theorem toZMod_injective : Function.Injective toZMod := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem toZMod_add (a b : F3) : toZMod (add a b) = toZMod a + toZMod b := by
  cases a <;> cases b <;> rfl

theorem toZMod_mul (a b : F3) : toZMod (mul a b) = toZMod a * toZMod b := by
  cases a <;> cases b <;> rfl

end F3

abbrev M3 := F3 × F3 × F3 × F3
abbrev T9 := F3 × F3 × F3 × F3 × F3 × F3 × F3 × F3 × F3

def toMat (m : M3) : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  !![m.1.toZMod, m.2.1.toZMod; m.2.2.1.toZMod, m.2.2.2.toZMod]

def gl2f (i : Fin 48) : M3 :=
  match i.1 with
  | 0 => (.z0, .z1, .z1, .z0)
  | 1 => (.z0, .z1, .z1, .z1)
  | 2 => (.z0, .z1, .z1, .z2)
  | 3 => (.z0, .z1, .z2, .z0)
  | 4 => (.z0, .z1, .z2, .z1)
  | 5 => (.z0, .z1, .z2, .z2)
  | 6 => (.z0, .z2, .z1, .z0)
  | 7 => (.z0, .z2, .z1, .z1)
  | 8 => (.z0, .z2, .z1, .z2)
  | 9 => (.z0, .z2, .z2, .z0)
  | 10 => (.z0, .z2, .z2, .z1)
  | 11 => (.z0, .z2, .z2, .z2)
  | 12 => (.z1, .z0, .z0, .z1)
  | 13 => (.z1, .z0, .z0, .z2)
  | 14 => (.z1, .z0, .z1, .z1)
  | 15 => (.z1, .z0, .z1, .z2)
  | 16 => (.z1, .z0, .z2, .z1)
  | 17 => (.z1, .z0, .z2, .z2)
  | 18 => (.z1, .z1, .z0, .z1)
  | 19 => (.z1, .z1, .z0, .z2)
  | 20 => (.z1, .z1, .z1, .z0)
  | 21 => (.z1, .z1, .z1, .z2)
  | 22 => (.z1, .z1, .z2, .z0)
  | 23 => (.z1, .z1, .z2, .z1)
  | 24 => (.z1, .z2, .z0, .z1)
  | 25 => (.z1, .z2, .z0, .z2)
  | 26 => (.z1, .z2, .z1, .z0)
  | 27 => (.z1, .z2, .z1, .z1)
  | 28 => (.z1, .z2, .z2, .z0)
  | 29 => (.z1, .z2, .z2, .z2)
  | 30 => (.z2, .z0, .z0, .z1)
  | 31 => (.z2, .z0, .z0, .z2)
  | 32 => (.z2, .z0, .z1, .z1)
  | 33 => (.z2, .z0, .z1, .z2)
  | 34 => (.z2, .z0, .z2, .z1)
  | 35 => (.z2, .z0, .z2, .z2)
  | 36 => (.z2, .z1, .z0, .z1)
  | 37 => (.z2, .z1, .z0, .z2)
  | 38 => (.z2, .z1, .z1, .z0)
  | 39 => (.z2, .z1, .z1, .z1)
  | 40 => (.z2, .z1, .z2, .z0)
  | 41 => (.z2, .z1, .z2, .z2)
  | 42 => (.z2, .z2, .z0, .z1)
  | 43 => (.z2, .z2, .z0, .z2)
  | 44 => (.z2, .z2, .z1, .z0)
  | 45 => (.z2, .z2, .z1, .z2)
  | 46 => (.z2, .z2, .z2, .z0)
  | _ => (.z2, .z2, .z2, .z1)

def gl2 (i : Fin 48) : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 :=
  let m := gl2f i
  (m.1.toZMod, m.2.1.toZMod, m.2.2.1.toZMod, m.2.2.2.toZMod)

def allIdx : List (Fin 48) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]

theorem mem_allIdx (i : Fin 48) : i ∈ allIdx := by
  fin_cases i <;> decide

theorem exists_gl2_eq (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) (hdet : M.det ≠ 0) :
    ∃ i : Fin 48, M = toMat (gl2f i) := by
  have h : ∀ a b c d : F3, a.toZMod * d.toZMod - b.toZMod * c.toZMod ≠ 0 →
      allIdx.any (fun i ↦ gl2f i == (a, b, c, d)) = true := by
    intro a b c d
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  have hdet' : (F3.ofZMod (M 0 0)).toZMod * (F3.ofZMod (M 1 1)).toZMod -
      (F3.ofZMod (M 0 1)).toZMod * (F3.ofZMod (M 1 0)).toZMod ≠ 0 := by
    simpa [F3.toZMod_ofZMod, Matrix.det_fin_two] using hdet
  obtain ⟨i, -, hi⟩ := List.any_eq_true.mp (h _ _ _ _ hdet')
  simp only [beq_iff_eq] at hi
  refine ⟨i, ?_⟩
  rw [hi]
  ext r s
  fin_cases r <;> fin_cases s <;> simp [toMat, F3.toZMod_ofZMod]

theorem gl2_injective : Function.Injective (fun i : Fin 48 ↦ toMat (gl2f i)) := by
  have h : allIdx.all (fun i ↦ allIdx.all (fun j ↦ !(gl2f i == gl2f j) || i == j)) = true := by
    decide
  intro i j hij
  have hi := List.all_eq_true.mp (List.all_eq_true.mp h i (mem_allIdx i)) j (mem_allIdx j)
  have h00 : (gl2f i).1 = (gl2f j).1 := F3.toZMod_injective (congrArg (fun M ↦ M 0 0) hij)
  have h01 : (gl2f i).2.1 = (gl2f j).2.1 := F3.toZMod_injective (congrArg (fun M ↦ M 0 1) hij)
  have h10 : (gl2f i).2.2.1 = (gl2f j).2.2.1 := F3.toZMod_injective (congrArg (fun M ↦ M 1 0) hij)
  have h11 : (gl2f i).2.2.2 = (gl2f j).2.2.2 := F3.toZMod_injective (congrArg (fun M ↦ M 1 1) hij)
  have hEq : gl2f i = gl2f j := Prod.ext h00 (Prod.ext h01 (Prod.ext h10 h11))
  simp only [hEq, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at hi
  exact hi

def fwd9 (u v w : M3) : T9 :=
  (F3.mul u.1 v.1,
   F3.add (F3.mul u.2.1 w.1) (F3.mul (F3.mul u.1 v.2.1) w.2.2.1),
   F3.add (F3.mul u.2.1 w.2.1) (F3.mul (F3.mul u.1 v.2.1) w.2.2.2),
   F3.mul u.2.2.1 v.1,
   F3.add (F3.mul u.2.2.2 w.1) (F3.mul (F3.mul u.2.2.1 v.2.1) w.2.2.1),
   F3.add (F3.mul u.2.2.2 w.2.1) (F3.mul (F3.mul u.2.2.1 v.2.1) w.2.2.2),
   v.2.2.1,
   F3.mul v.2.2.2 w.2.2.1,
   F3.mul v.2.2.2 w.2.2.2)

def rev9 (x y z : M3) : T9 :=
  (F3.mul x.1 y.1,
   F3.mul y.1 x.2.1,
   y.2.1,
   F3.add (F3.mul z.1 x.2.2.1) (F3.mul (F3.mul z.2.1 y.2.2.1) x.1),
   F3.add (F3.mul z.1 x.2.2.2) (F3.mul (F3.mul z.2.1 y.2.2.1) x.2.1),
   F3.mul z.2.1 y.2.2.2,
   F3.add (F3.mul z.2.2.1 x.2.2.1) (F3.mul (F3.mul z.2.2.2 y.2.2.1) x.1),
   F3.add (F3.mul z.2.2.1 x.2.2.2) (F3.mul (F3.mul z.2.2.2 y.2.2.1) x.2.1),
   F3.mul y.2.2.2 z.2.2.2)

def eq9 (a b : T9) : Bool :=
  (a.1 == b.1) && (a.2.1 == b.2.1) && (a.2.2.1 == b.2.2.1) &&
  (a.2.2.2.1 == b.2.2.2.1) && (a.2.2.2.2.1 == b.2.2.2.2.1) &&
  (a.2.2.2.2.2.1 == b.2.2.2.2.2.1) && (a.2.2.2.2.2.2.1 == b.2.2.2.2.2.2.1) &&
  (a.2.2.2.2.2.2.2.1 == b.2.2.2.2.2.2.2.1) && (a.2.2.2.2.2.2.2.2 == b.2.2.2.2.2.2.2.2)

theorem eq9_iff (a b : T9) : eq9 a b = true ↔ a = b := by
  rcases a with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
  rcases b with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩
  simp [eq9, and_assoc]

theorem local_toMat_iff (x y z u v w : M3) :
    emb12 (toMat u) * emb13 (toMat v) * emb23 (toMat w) =
        emb23 (toMat z) * emb13 (toMat y) * emb12 (toMat x) ↔
      fwd9 u v w = rev9 x y z := by
  constructor
  · intro h
    have h00 := congrArg (fun M ↦ M 0 0) h
    have h01 := congrArg (fun M ↦ M 0 1) h
    have h02 := congrArg (fun M ↦ M 0 2) h
    have h10 := congrArg (fun M ↦ M 1 0) h
    have h11 := congrArg (fun M ↦ M 1 1) h
    have h12 := congrArg (fun M ↦ M 1 2) h
    have h20 := congrArg (fun M ↦ M 2 0) h
    have h21 := congrArg (fun M ↦ M 2 1) h
    have h22 := congrArg (fun M ↦ M 2 2) h
    simp [toMat, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] at h00 h01 h02 h10 h11 h12 h20 h21 h22
    simp only [fwd9, rev9, Prod.mk.injEq]
    refine ⟨F3.toZMod_injective (by simp only [F3.toZMod_mul]; linear_combination h00),
      F3.toZMod_injective (by simp only [F3.toZMod_add, F3.toZMod_mul]; linear_combination h01),
      F3.toZMod_injective (by simp only [F3.toZMod_add, F3.toZMod_mul]; linear_combination h02),
      F3.toZMod_injective (by simp only [F3.toZMod_add, F3.toZMod_mul]; linear_combination h10),
      F3.toZMod_injective (by simp only [F3.toZMod_add, F3.toZMod_mul]; linear_combination h11),
      F3.toZMod_injective (by simp only [F3.toZMod_add, F3.toZMod_mul]; linear_combination h12),
      F3.toZMod_injective (by simp only [F3.toZMod_add, F3.toZMod_mul]; linear_combination h20),
      F3.toZMod_injective (by simp only [F3.toZMod_add, F3.toZMod_mul]; linear_combination h21),
      F3.toZMod_injective (by simp only [F3.toZMod_mul]; linear_combination h22)⟩
  · intro h
    simp only [fwd9, rev9, Prod.mk.injEq] at h
    obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := h
    have e00 := congrArg F3.toZMod h00
    have e01 := congrArg F3.toZMod h01
    have e02 := congrArg F3.toZMod h02
    have e10 := congrArg F3.toZMod h10
    have e11 := congrArg F3.toZMod h11
    have e12 := congrArg F3.toZMod h12
    have e20 := congrArg F3.toZMod h20
    have e21 := congrArg F3.toZMod h21
    have e22 := congrArg F3.toZMod h22
    simp only [F3.toZMod_add, F3.toZMod_mul] at e00 e01 e02 e10 e11 e12 e20 e21 e22
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [toMat, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ]
    · linear_combination e00
    · linear_combination e01
    · linear_combination e02
    · linear_combination e10
    · linear_combination e11
    · linear_combination e12
    · linear_combination e20
    · linear_combination e21
    · linear_combination e22

def solsOf (forb : Fin 48 → Bool) (x y z : Fin 48) :
    List (Fin 48 × Fin 48 × Fin 48) :=
  let t := rev9 (gl2f x) (gl2f y) (gl2f z)
  let t00 := t.1
  let t10 := t.2.2.2.1
  let t20 := t.2.2.2.2.2.2.1
  let t21 := t.2.2.2.2.2.2.2.1
  let t22 := t.2.2.2.2.2.2.2.2
  let vs := allIdx.filter fun v ↦ !forb v && ((gl2f v).2.2.1 == t20)
  vs.flatMap fun v ↦
    let gv := gl2f v
    let us := allIdx.filter fun u ↦
      !forb u && (F3.mul (gl2f u).1 gv.1 == t00) && (F3.mul (gl2f u).2.2.1 gv.1 == t10)
    let ws := allIdx.filter fun w ↦
      !forb w && (F3.mul gv.2.2.2 (gl2f w).2.2.1 == t21) && (F3.mul gv.2.2.2 (gl2f w).2.2.2 == t22)
    us.flatMap fun u ↦
      ws.filterMap fun w ↦
        if eq9 (fwd9 (gl2f u) gv (gl2f w)) t then some (u, v, w) else none

theorem mem_solsOf {forb : Fin 48 → Bool} {x y z u v w : Fin 48}
    (hu : forb u = false) (hv : forb v = false) (hw : forb w = false)
    (heq : fwd9 (gl2f u) (gl2f v) (gl2f w) = rev9 (gl2f x) (gl2f y) (gl2f z)) :
    (u, v, w) ∈ solsOf forb x y z := by
  have h00 : F3.mul (gl2f u).1 (gl2f v).1 = (rev9 (gl2f x) (gl2f y) (gl2f z)).1 :=
    congrArg Prod.fst heq
  have h10 : F3.mul (gl2f u).2.2.1 (gl2f v).1 = (rev9 (gl2f x) (gl2f y) (gl2f z)).2.2.2.1 :=
    congrArg (fun t : T9 ↦ t.2.2.2.1) heq
  have h20 : (gl2f v).2.2.1 = (rev9 (gl2f x) (gl2f y) (gl2f z)).2.2.2.2.2.2.1 :=
    congrArg (fun t : T9 ↦ t.2.2.2.2.2.2.1) heq
  have h21 : F3.mul (gl2f v).2.2.2 (gl2f w).2.2.1 = (rev9 (gl2f x) (gl2f y) (gl2f z)).2.2.2.2.2.2.2.1 :=
    congrArg (fun t : T9 ↦ t.2.2.2.2.2.2.2.1) heq
  have h22 : F3.mul (gl2f v).2.2.2 (gl2f w).2.2.2 = (rev9 (gl2f x) (gl2f y) (gl2f z)).2.2.2.2.2.2.2.2 :=
    congrArg (fun t : T9 ↦ t.2.2.2.2.2.2.2.2) heq
  simp only [solsOf, List.mem_flatMap, List.mem_filter, List.mem_filterMap,
    Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
  refine ⟨v, ⟨mem_allIdx v, hv, h20⟩, u, ⟨mem_allIdx u, ⟨hu, h00⟩, h10⟩,
    w, ⟨mem_allIdx w, ⟨hw, h21⟩, h22⟩, ?_⟩
  rw [(eq9_iff _ _).mpr heq]
  rfl

inductive RefTree where
  | noSol (x y z : Fin 48)
  | twoSols (x y z u₁ v₁ w₁ u₂ v₂ w₂ : Fin 48)
  | split (x y z : Fin 48) (branches : List (Fin 48 × Fin 48 × Fin 48 × RefTree))

def checkTree (forb : Fin 48 → Bool) : Nat → List (Fin 48) → RefTree → Bool
  | 0, _, _ => false
  | _ + 1, K, .noSol x y z =>
      K.elem x && K.elem y && K.elem z && (solsOf forb x y z).isEmpty
  | _ + 1, K, .twoSols x y z u₁ v₁ w₁ u₂ v₂ w₂ =>
      K.elem x && K.elem y && K.elem z &&
      K.elem u₁ && K.elem v₁ && K.elem w₁ &&
      K.elem u₂ && K.elem v₂ && K.elem w₂ &&
      !(u₁ == u₂ && v₁ == v₂ && w₁ == w₂) &&
      eq9 (fwd9 (gl2f u₁) (gl2f v₁) (gl2f w₁)) (rev9 (gl2f x) (gl2f y) (gl2f z)) &&
      eq9 (fwd9 (gl2f u₂) (gl2f v₂) (gl2f w₂)) (rev9 (gl2f x) (gl2f y) (gl2f z))
  | fuel + 1, K, .split x y z branches =>
      K.elem x && K.elem y && K.elem z &&
      (solsOf forb x y z).all fun (u, v, w) ↦
        branches.any fun (bu, bv, bw, sub) ↦
          (bu == u && bv == v && bw == w) && checkTree forb fuel (u :: v :: w :: K) sub

theorem refTree_sound
    (S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))) (hdet : ∀ M ∈ S, M.det ≠ 0)
    (R : Triple S → Triple S) (hloc : ∀ q q', LocalEquation Subtype.val q q' ↔ q' = R q)
    (forb : Fin 48 → Bool) (hforb : ∀ i, forb i = true → toMat (gl2f i) ∉ S) :
    ∀ (fuel : Nat) (t : RefTree) (K : List (Fin 48)), (∀ i ∈ K, toMat (gl2f i) ∈ S) →
      checkTree forb fuel K t = true → False := by
  have hex : ∀ x y z : Fin 48, toMat (gl2f x) ∈ S → toMat (gl2f y) ∈ S → toMat (gl2f z) ∈ S →
      ∃ u v w : Fin 48, toMat (gl2f u) ∈ S ∧ toMat (gl2f v) ∈ S ∧ toMat (gl2f w) ∈ S ∧
        fwd9 (gl2f u) (gl2f v) (gl2f w) = rev9 (gl2f x) (gl2f y) (gl2f z) := by
    intro x y z hx hy hz
    rcases hR : R (⟨toMat (gl2f x), hx⟩, ⟨toMat (gl2f y), hy⟩, ⟨toMat (gl2f z), hz⟩) with ⟨u, v, w⟩
    have heq := (hloc _ _).mpr hR.symm
    obtain ⟨iu, hiu⟩ := exists_gl2_eq u.1 (hdet u.1 u.2)
    obtain ⟨iv, hiv⟩ := exists_gl2_eq v.1 (hdet v.1 v.2)
    obtain ⟨iw, hiw⟩ := exists_gl2_eq w.1 (hdet w.1 w.2)
    refine ⟨iu, iv, iw, hiu ▸ u.2, hiv ▸ v.2, hiw ▸ w.2, ?_⟩
    rw [← local_toMat_iff]
    rw [← hiu, ← hiv, ← hiw]
    exact heq
  have hnotforb : ∀ i, toMat (gl2f i) ∈ S → forb i = false := by
    intro i hi
    cases hf : forb i
    · rfl
    · exact (hforb i hf hi).elim
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; exact Bool.noConfusion h
  | succ fuel ih =>
    intro t K hK hcheck
    cases t with
    | noSol x y z =>
      simp only [checkTree, Bool.and_eq_true, List.elem_eq_mem, decide_eq_true_eq,
        List.isEmpty_iff] at hcheck
      obtain ⟨⟨⟨hx, hy⟩, hz⟩, hemp⟩ := hcheck
      obtain ⟨u, v, w, hu, hv, hw, heq⟩ := hex x y z (hK x hx) (hK y hy) (hK z hz)
      have hmem := mem_solsOf (hnotforb u hu) (hnotforb v hv) (hnotforb w hw) heq
      rw [hemp] at hmem
      exact List.not_mem_nil hmem
    | twoSols x y z u₁ v₁ w₁ u₂ v₂ w₂ =>
      simp only [checkTree, Bool.and_eq_true, List.elem_eq_mem, decide_eq_true_eq, eq9_iff,
        Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hcheck
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hx, hy⟩, hz⟩, hu1⟩, hv1⟩, hw1⟩, hu2⟩, hv2⟩, hw2⟩, hne⟩, heq1⟩, heq2⟩ := hcheck
      let q : Triple S := (⟨_, hK x hx⟩, ⟨_, hK y hy⟩, ⟨_, hK z hz⟩)
      let q1 : Triple S := (⟨_, hK u₁ hu1⟩, ⟨_, hK v₁ hv1⟩, ⟨_, hK w₁ hw1⟩)
      let q2 : Triple S := (⟨_, hK u₂ hu2⟩, ⟨_, hK v₂ hv2⟩, ⟨_, hK w₂ hw2⟩)
      have e1 : q1 = R q := (hloc q q1).mp ((local_toMat_iff _ _ _ _ _ _).mpr heq1)
      have e2 : q2 = R q := (hloc q q2).mp ((local_toMat_iff _ _ _ _ _ _).mpr heq2)
      have e12 : q1 = q2 := e1.trans e2.symm
      have eu : u₁ = u₂ := gl2_injective (congrArg (fun p : Triple S ↦ p.1.1) e12)
      have ev : v₁ = v₂ := gl2_injective (congrArg (fun p : Triple S ↦ p.2.1.1) e12)
      have ew : w₁ = w₂ := gl2_injective (congrArg (fun p : Triple S ↦ p.2.2.1) e12)
      rcases hne with (h | h) | h
      · exact h eu
      · exact h ev
      · exact h ew
    | split x y z branches =>
      simp only [checkTree, Bool.and_eq_true, List.elem_eq_mem, decide_eq_true_eq, List.all_eq_true,
        List.any_eq_true, beq_iff_eq] at hcheck
      obtain ⟨⟨⟨hx, hy⟩, hz⟩, hall⟩ := hcheck
      obtain ⟨u, v, w, hu, hv, hw, heq⟩ := hex x y z (hK x hx) (hK y hy) (hK z hz)
      have hmem := mem_solsOf (hnotforb u hu) (hnotforb v hv) (hnotforb w hw) heq
      obtain ⟨⟨bu, bv, bw, sub⟩, _, -, hsub⟩ := hall (u, v, w) hmem
      refine ih sub (u :: v :: w :: K) ?_ hsub
      intro i hi
      simp only [List.mem_cons] at hi
      rcases hi with rfl | rfl | rfl | hi
      · exact hu
      · exact hv
      · exact hw
      · exact hK i hi

theorem local_iff_image_antiTranspose
    (S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)))
    (R : Triple S → Triple S) (hloc : ∀ q q', LocalEquation Subtype.val q q' ↔ q' = R q) :
    ∃ R' : Triple (antiTranspose '' S) → Triple (antiTranspose '' S),
      ∀ q q', LocalEquation Subtype.val q q' ↔ q' = R' q := by
  let invS : antiTranspose '' S → S := fun x ↦
    ⟨antiTranspose x.1, by obtain ⟨M, hM, hEq⟩ := x.2; rw [← hEq, antiTranspose_involutive]; exact hM⟩
  let toImg : S → antiTranspose '' S := fun x ↦ ⟨antiTranspose x.1, ⟨x.1, x.2, rfl⟩⟩
  let R' : Triple (antiTranspose '' S) → Triple (antiTranspose '' S) := fun q ↦
    let r := R (invS q.2.2, invS q.2.1, invS q.1)
    (toImg r.2.2, toImg r.2.1, toImg r.1)
  refine ⟨R', fun q q' ↦ ?_⟩
  have hinv_to : ∀ x : antiTranspose '' S, antiTranspose (invS x).1 = x.1 := fun x ↦
    antiTranspose_involutive x.1
  have hlhs : LocalEquation Subtype.val q q' ↔
      LocalEquation Subtype.val (invS q.2.2, invS q.2.1, invS q.1)
        (invS q'.2.2, invS q'.2.1, invS q'.1) := by
    change emb12 q'.1.1 * emb13 q'.2.1.1 * emb23 q'.2.2.1 =
        emb23 q.2.2.1 * emb13 q.2.1.1 * emb12 q.1.1 ↔ _
    rw [← hinv_to q.1, ← hinv_to q.2.1, ← hinv_to q.2.2,
      ← hinv_to q'.1, ← hinv_to q'.2.1, ← hinv_to q'.2.2]
    exact localEquation_antiTranspose_iff _ _ _ _ _ _
  rw [hlhs, hloc]
  constructor
  · intro h
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · have := congrArg (fun t : Triple S ↦ antiTranspose t.2.2.1) h
      simpa [R', toImg, hinv_to] using this
    · have := congrArg (fun t : Triple S ↦ antiTranspose t.2.1.1) h
      simpa [R', toImg, hinv_to] using this
    · have := congrArg (fun t : Triple S ↦ antiTranspose t.1.1) h
      simpa [R', toImg, hinv_to] using this
  · intro h
    rw [h]
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · exact antiTranspose_involutive _
    · exact antiTranspose_involutive _
    · exact antiTranspose_involutive _

theorem local_iff_image_diagScale (α : (ZMod 3)ˣ)
    (S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)))
    (R : Triple S → Triple S) (hloc : ∀ q q', LocalEquation Subtype.val q q' ↔ q' = R q) :
    ∃ R' : Triple (diagScale α '' S) → Triple (diagScale α '' S),
      ∀ q q', LocalEquation Subtype.val q q' ↔ q' = R' q := by
  let invS : diagScale α '' S → S := fun x ↦
    ⟨diagScale α⁻¹ x.1, by obtain ⟨M, hM, hEq⟩ := x.2; rw [← hEq, diagScale_inv]; exact hM⟩
  let toImg : S → diagScale α '' S := fun x ↦ ⟨diagScale α x.1, ⟨x.1, x.2, rfl⟩⟩
  let R' : Triple (diagScale α '' S) → Triple (diagScale α '' S) := fun q ↦
    let r := R (invS q.1, invS q.2.1, invS q.2.2)
    (toImg r.1, toImg r.2.1, toImg r.2.2)
  refine ⟨R', fun q q' ↦ ?_⟩
  have hinv_to : ∀ x : diagScale α '' S, diagScale α (invS x).1 = x.1 := fun x ↦ by
    obtain ⟨M, -, hx⟩ := x.2
    change diagScale α (diagScale α⁻¹ x.1) = x.1
    rw [← hx, diagScale_inv]
  have hlhs : LocalEquation Subtype.val q q' ↔
      LocalEquation Subtype.val (invS q.1, invS q.2.1, invS q.2.2)
        (invS q'.1, invS q'.2.1, invS q'.2.2) := by
    change emb12 q'.1.1 * emb13 q'.2.1.1 * emb23 q'.2.2.1 =
        emb23 q.2.2.1 * emb13 q.2.1.1 * emb12 q.1.1 ↔ _
    rw [← hinv_to q.1, ← hinv_to q.2.1, ← hinv_to q.2.2,
      ← hinv_to q'.1, ← hinv_to q'.2.1, ← hinv_to q'.2.2]
    exact localEquation_diagScale_iff α _ _ _ _ _ _
  rw [hlhs, hloc]
  constructor
  · intro h
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · have := congrArg (fun t : Triple S ↦ diagScale α t.1.1) h
      simpa [R', toImg, hinv_to] using this
    · have := congrArg (fun t : Triple S ↦ diagScale α t.2.1.1) h
      simpa [R', toImg, hinv_to] using this
    · have := congrArg (fun t : Triple S ↦ diagScale α t.2.2.1) h
      simpa [R', toImg, hinv_to] using this
  · intro h
    rw [h]
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · exact diagScale_inv α _
    · exact diagScale_inv α _
    · exact diagScale_inv α _

/-! ### Predicate definitions and certificates -/

def forbJ (i : Fin 48) : Bool := i == ⟨0, by decide⟩
def isFullB (i : Fin 48) : Bool :=
  let m := gl2f i; !(m.1 == .z0) && !(m.2.1 == .z0) && !(m.2.2.1 == .z0) && !(m.2.2.2 == .z0)
def forbJFull (i : Fin 48) : Bool := forbJ i || isFullB i
def forbNotB2Diag (i : Fin 48) : Bool :=
  let m := gl2f i; !(m.2.2.1 == .z0) || (m.2.1 == .z0 && m.2.2.1 == .z0)
def forbNotL2Diag (i : Fin 48) : Bool :=
  let m := gl2f i; !(m.2.1 == .z0) || (m.2.1 == .z0 && m.2.2.1 == .z0)
def forbNotB2Keep (d0 : Fin 48) (i : Fin 48) : Bool :=
  let m := gl2f i; !(m.2.2.1 == .z0) || (m.2.1 == .z0 && !(i == d0))
def forbNotL2Keep (d0 : Fin 48) (i : Fin 48) : Bool :=
  let m := gl2f i; !(m.2.1 == .z0) || (m.2.2.1 == .z0 && !(i == d0))

def ulCerts : List (Fin 48 × Fin 48 × RefTree) := [
  (18, 14, .noSol 18 14 18),
  (18, 15, .noSol 15 18 15),
  (18, 16, .split 16 16 18 [(14, 16, 18, .noSol 14 18 16), (14, 17, 19, .noSol 14 18 16), (15, 16, 42, .noSol 15 18 15), (15, 17, 43, .noSol 15 18 15), (34, 34, 18, .noSol 34 18 16), (34, 35, 19, .noSol 16 18 35), (35, 34, 42, .noSol 16 18 35), (35, 35, 43, .noSol 16 18 35)]),
  (18, 17, .noSol 17 18 17),
  (18, 32, .noSol 18 32 18),
  (18, 33, .noSol 18 33 18),
  (18, 34, .noSol 34 18 34),
  (18, 35, .split 18 18 35 [(12, 19, 32, .noSol 18 32 18), (12, 24, 35, .noSol 18 35 24), (13, 19, 14, .noSol 14 19 14), (13, 24, 17, .noSol 17 18 17), (30, 36, 35, .noSol 18 35 36), (30, 43, 32, .noSol 18 32 18), (31, 36, 17, .noSol 17 18 17), (31, 43, 14, .noSol 14 43 14)]),
  (24, 14, .noSol 14 24 14),
  (24, 15, .noSol 24 15 24),
  (24, 16, .noSol 16 24 16),
  (24, 17, .split 17 24 17 [(23, 21, 23, .noSol 17 23 17), (23, 27, 21, .noSol 17 23 17), (29, 21, 47, .noSol 17 24 29), (29, 27, 45, .noSol 17 24 27), (39, 39, 21, .noSol 17 24 39), (39, 45, 23, .noSol 17 23 17), (45, 39, 45, .noSol 17 24 39), (45, 45, 47, .noSol 17 47 17)]),
  (24, 32, .noSol 24 32 24),
  (24, 33, .noSol 24 33 24),
  (24, 34, .split 24 24 24 [(19, 18, 36, .noSol 18 34 24), (19, 25, 37, .noSol 19 34 19), (24, 18, 24, .noSol 18 34 24), (24, 25, 25, .noSol 25 34 24), (37, 37, 37, .noSol 34 37 34), (37, 42, 36, .noSol 24 34 42), (42, 37, 25, .noSol 24 34 42), (42, 42, 24, .noSol 24 34 42)]),
  (24, 35, .noSol 35 24 35),
  (19, 14, .noSol 14 19 14),
  (19, 15, .split 15 15 19 [(16, 16, 42, .noSol 15 42 15), (16, 17, 43, .noSol 15 19 17), (17, 16, 18, .noSol 15 18 15), (17, 17, 19, .noSol 15 19 17), (32, 34, 42, .noSol 15 19 32), (32, 35, 43, .noSol 15 19 32), (33, 34, 18, .noSol 15 18 15), (33, 35, 19, .noSol 15 19 35)]),
  (19, 16, .noSol 16 19 16),
  (19, 17, .noSol 19 17 19),
  (19, 32, .split 19 32 19 [(23, 41, 27, .noSol 19 27 19), (23, 47, 29, .noSol 19 32 23), (29, 41, 39, .noSol 19 39 19), (29, 47, 41, .noSol 19 32 47), (39, 23, 29, .noSol 19 32 23), (39, 29, 27, .noSol 19 27 19), (45, 23, 41, .noSol 19 32 23), (45, 29, 39, .noSol 19 32 45)]),
  (19, 33, .noSol 33 19 33),
  (19, 34, .noSol 19 34 19),
  (19, 35, .noSol 19 35 19),
  (25, 14, .split 14 14 14 [(14, 16, 14, .noSol 14 25 16), (14, 17, 17, .noSol 17 25 14), (15, 16, 32, .noSol 14 25 15), (15, 17, 35, .noSol 14 25 15), (34, 34, 14, .noSol 14 25 34), (34, 35, 17, .noSol 14 25 34), (35, 34, 32, .noSol 14 25 34), (35, 35, 35, .noSol 25 35 25)]),
  (25, 15, .noSol 15 25 15),
  (25, 16, .noSol 25 16 25),
  (25, 17, .noSol 17 25 17),
  (25, 32, .noSol 32 25 32),
  (25, 33, .split 25 25 33 [(18, 19, 15, .noSol 15 18 15), (18, 24, 16, .noSol 16 24 16), (25, 19, 33, .noSol 19 33 25), (25, 24, 34, .noSol 24 33 24), (36, 36, 16, .noSol 16 36 16), (36, 43, 15, .noSol 15 25 15), (43, 36, 34, .noSol 25 33 43), (43, 43, 33, .noSol 25 33 43)]),
  (25, 34, .noSol 25 34 25),
  (25, 35, .noSol 25 35 25)
]
def certA2 : RefTree := .split 6 6 6 [(1, 6, 11, .twoSols 6 6 6 1 6 11 11 6 1), (2, 6, 10, .twoSols 6 6 6 2 6 10 10 6 2), (3, 6, 6, .twoSols 3 3 3 3 6 3 6 6 6), (4, 6, 7, .twoSols 4 6 4 4 6 7 7 6 4), (5, 6, 8, .twoSols 5 6 5 5 6 8 8 6 5), (6, 6, 3, .twoSols 3 3 3 3 6 3 6 6 6), (7, 6, 4, .twoSols 4 6 4 4 6 7 7 6 4), (8, 6, 5, .twoSols 5 6 5 5 6 8 8 6 5), (10, 6, 2, .twoSols 6 6 6 2 6 10 10 6 2), (11, 6, 1, .twoSols 6 6 6 1 6 11 11 6 1), (12, 6, 12, .twoSols 6 12 6 6 6 12 12 6 6), (13, 6, 30, .twoSols 6 6 6 13 6 30 30 6 13), (14, 6, 18, .noSol 14 6 14), (15, 6, 42, .noSol 15 42 15), (16, 6, 24, .noSol 16 6 16), (17, 6, 36, .noSol 17 36 17), (18, 6, 14, .noSol 14 6 14), (19, 6, 34, .noSol 19 34 19), (20, 6, 46, .twoSols 6 6 6 20 6 46 46 6 20), (22, 6, 26, .twoSols 6 6 6 22 6 26 26 6 22), (24, 6, 16, .noSol 16 6 16), (25, 6, 32, .noSol 25 32 25), (26, 6, 22, .twoSols 6 6 6 22 6 26 26 6 22), (28, 6, 38, .twoSols 6 6 6 28 6 38 38 6 28), (30, 6, 13, .twoSols 6 6 6 13 6 30 30 6 13), (31, 6, 31, .twoSols 6 31 6 6 6 31 31 6 6), (32, 6, 25, .noSol 25 32 25), (33, 6, 37, .noSol 33 6 33), (34, 6, 19, .noSol 19 34 19), (35, 6, 43, .noSol 35 6 35), (36, 6, 17, .noSol 17 36 17), (37, 6, 33, .noSol 33 6 33), (38, 6, 28, .twoSols 6 6 6 28 6 38 38 6 28), (40, 6, 44, .twoSols 6 6 6 40 6 44 44 6 40), (42, 6, 15, .noSol 15 42 15), (43, 6, 35, .noSol 35 6 35), (44, 6, 40, .twoSols 6 6 6 40 6 44 44 6 40), (46, 6, 20, .twoSols 6 6 6 20 6 46 46 6 20)]
def certH1 : RefTree := .split 1 1 1 [(2, 2, 2, .split 1 1 2 [(12, 2, 18, .noSol 12 1 18), (12, 7, 19, .noSol 12 1 19), (13, 2, 42, .noSol 13 1 42), (13, 7, 43, .noSol 13 1 43), (14, 2, 12, .noSol 1 1 14), (14, 7, 13, .noSol 1 1 14), (15, 2, 30, .noSol 1 1 15), (15, 7, 31, .noSol 1 1 15), (16, 2, 24, .noSol 1 1 16), (16, 7, 25, .noSol 1 1 16), (17, 2, 36, .noSol 1 1 17), (17, 7, 37, .noSol 1 1 17), (30, 1, 19, .noSol 19 1 1), (30, 8, 18, .noSol 18 1 1), (31, 1, 43, .noSol 31 1 43), (31, 8, 42, .noSol 31 1 42), (32, 1, 25, .noSol 1 1 32), (32, 8, 24, .noSol 1 1 32), (33, 1, 37, .noSol 1 1 33), (33, 8, 36, .noSol 1 1 33), (34, 1, 13, .noSol 1 1 34), (34, 8, 12, .noSol 1 1 34), (35, 1, 31, .noSol 1 1 35), (35, 8, 30, .noSol 1 1 35)]), (2, 7, 4, .twoSols 1 1 1 2 2 2 2 7 4), (5, 1, 4, .split 4 1 5 [(2, 1, 2, .twoSols 1 1 1 2 2 2 5 1 4), (2, 8, 4, .twoSols 1 1 1 2 2 2 5 1 4), (5, 2, 4, .twoSols 1 1 1 2 2 2 5 1 4), (5, 7, 2, .twoSols 1 1 1 2 2 2 2 7 4), (7, 1, 8, .twoSols 1 1 5 5 5 4 7 4 8), (7, 8, 10, .twoSols 1 1 1 5 1 4 7 7 10), (10, 2, 10, .twoSols 1 1 1 2 2 2 5 1 4), (10, 7, 8, .twoSols 1 1 1 5 1 4 7 7 10)]), (5, 8, 2, .twoSols 1 1 1 2 2 2 5 8 2), (7, 2, 8, .twoSols 1 1 1 2 2 2 7 2 8), (7, 7, 10, .twoSols 1 1 1 7 7 10 10 1 10), (10, 1, 10, .split 1 1 10 [(12, 4, 42, .noSol 12 1 42), (12, 11, 43, .noSol 12 1 43), (13, 4, 18, .noSol 13 1 18), (13, 11, 19, .noSol 13 1 19), (14, 4, 36, .noSol 1 1 14), (14, 11, 37, .noSol 1 1 14), (15, 4, 24, .noSol 1 1 15), (15, 11, 25, .noSol 1 1 15), (16, 4, 30, .noSol 1 1 16), (16, 11, 31, .noSol 1 1 16), (17, 4, 12, .noSol 1 1 17), (17, 11, 13, .noSol 1 1 17), (30, 5, 43, .noSol 30 1 43), (30, 10, 42, .noSol 30 1 42), (31, 5, 19, .noSol 19 1 1), (31, 10, 18, .noSol 18 1 1), (32, 5, 31, .noSol 1 1 32), (32, 10, 30, .noSol 1 1 32), (33, 5, 13, .noSol 1 1 33), (33, 10, 12, .noSol 1 1 33), (34, 5, 37, .noSol 1 1 34), (34, 10, 36, .noSol 1 1 34), (35, 5, 25, .noSol 1 1 35), (35, 10, 24, .noSol 1 1 35)]), (10, 8, 8, .twoSols 1 1 1 10 1 10 10 8 8)]
def certH2 : RefTree := .split 7 7 7 [(12, 2, 25, .noSol 12 2 25), (12, 7, 24, .noSol 12 7 24), (13, 2, 37, .noSol 13 2 37), (13, 7, 36, .noSol 13 7 36), (14, 2, 13, .noSol 2 2 14), (14, 7, 12, .noSol 7 7 14), (15, 2, 31, .noSol 2 2 15), (15, 7, 30, .noSol 7 7 15), (16, 2, 19, .noSol 2 2 16), (16, 7, 18, .noSol 7 7 16), (17, 2, 43, .noSol 2 2 17), (17, 7, 42, .noSol 7 7 17), (30, 1, 24, .noSol 24 1 1), (30, 8, 25, .noSol 25 7 7), (31, 1, 36, .noSol 31 1 36), (31, 8, 37, .noSol 31 7 37), (32, 1, 18, .noSol 1 1 32), (32, 8, 19, .noSol 7 7 32), (33, 1, 42, .noSol 1 1 33), (33, 8, 43, .noSol 7 7 33), (34, 1, 12, .noSol 1 1 34), (34, 8, 13, .noSol 7 7 34), (35, 1, 30, .noSol 1 1 35), (35, 8, 31, .noSol 7 7 35)]
def b2NoDiagCerts : List (Fin 48 × Fin 48 × RefTree) := [
  (18, 19, .noSol 18 18 18),
  (18, 24, .noSol 18 18 18),
  (18, 25, .noSol 18 18 18),
  (18, 36, .noSol 18 18 18),
  (18, 37, .noSol 18 18 18),
  (18, 42, .noSol 18 18 18),
  (18, 43, .noSol 18 18 18),
  (24, 18, .noSol 18 18 18),
  (24, 19, .noSol 19 19 19),
  (24, 25, .noSol 24 25 24),
  (24, 36, .noSol 36 24 24),
  (24, 37, .noSol 24 37 24),
  (24, 42, .noSol 24 24 42),
  (24, 43, .noSol 24 24 43),
  (19, 18, .noSol 18 18 18),
  (19, 24, .noSol 19 19 19),
  (19, 25, .noSol 19 19 19),
  (19, 36, .noSol 19 19 19),
  (19, 37, .noSol 19 19 19),
  (19, 42, .noSol 19 19 19),
  (19, 43, .noSol 19 19 19),
  (25, 18, .noSol 18 18 18),
  (25, 19, .noSol 19 19 19),
  (25, 24, .noSol 24 25 24),
  (25, 36, .noSol 25 36 25),
  (25, 37, .noSol 37 25 25),
  (25, 42, .noSol 25 25 42),
  (25, 43, .noSol 25 25 43)
]
def b2Diag11Certs : List (Fin 48 × RefTree) := [
  (19, .split 12 19 19 [(12, 18, 24, .twoSols 12 18 19 12 19 18 12 24 19), (12, 25, 25, .split 19 19 19 [(19, 12, 18, .twoSols 12 18 18 12 18 18 12 25 19), (24, 12, 42, .twoSols 12 24 24 12 19 25 12 24 24)])]),
  (25, .split 12 25 25 [(12, 19, 19, .split 19 19 19 [(19, 12, 18, .twoSols 12 18 18 12 18 18 12 25 19), (24, 12, 42, .twoSols 12 24 24 12 19 25 12 24 24)]), (12, 24, 18, .twoSols 12 18 24 12 18 24 12 25 25)]),
  (36, .split 36 36 12 [(24, 18, 12, .twoSols 18 12 18 18 24 18 36 36 18), (42, 42, 12, .split 36 36 36 [(18, 12, 36, .twoSols 18 18 12 18 18 12 36 42 12), (25, 12, 24, .twoSols 24 12 24 24 24 24 42 36 24)])]),
  (37, .split 12 37 37 [(12, 36, 42, .twoSols 12 36 37 12 37 36 12 42 37), (12, 43, 43, .split 37 37 37 [(19, 12, 36, .twoSols 12 36 36 12 36 36 12 43 37), (24, 12, 24, .twoSols 24 12 24 24 24 24 37 43 37)])]),
  (42, .split 42 42 12 [(18, 24, 12, .twoSols 18 24 42 24 18 42 42 42 42), (36, 36, 12, .split 36 36 36 [(18, 12, 36, .twoSols 18 18 12 18 18 12 36 42 12), (25, 12, 24, .twoSols 24 12 24 24 24 24 42 36 24)])]),
  (43, .split 12 43 43 [(12, 37, 37, .split 37 37 37 [(19, 12, 36, .twoSols 12 36 36 12 36 36 12 43 37), (24, 12, 24, .twoSols 24 12 24 24 24 24 37 43 37)]), (12, 42, 36, .twoSols 12 36 42 12 36 42 12 43 43)])
]
def b2Diag12Certs : List (Fin 48 × RefTree) := [
  (18, .split 13 18 13 [(13, 24, 13, .split 18 18 18 [(18, 13, 19, .twoSols 13 19 18 13 19 18 13 24 19), (25, 13, 43, .twoSols 13 18 18 13 18 24 13 25 25)])]),
  (24, .split 13 24 13 [(13, 18, 13, .split 18 18 18 [(18, 13, 19, .twoSols 13 19 18 13 19 18 13 24 19), (25, 13, 43, .twoSols 13 18 18 13 18 24 13 25 25)])]),
  (36, .split 13 36 13 [(13, 42, 13, .split 36 36 36 [(18, 13, 37, .twoSols 13 37 36 13 37 36 13 42 37), (25, 13, 25, .twoSols 25 25 25 25 25 25 36 42 36)])]),
  (37, .split 13 37 13 [(13, 43, 13, .split 37 37 37 [(19, 13, 37, .twoSols 19 13 19 19 19 19 37 43 19), (24, 13, 25, .twoSols 24 13 43 25 24 24 43 43 25)])]),
  (42, .split 13 42 13 [(13, 36, 13, .split 36 36 36 [(18, 13, 37, .twoSols 13 37 36 13 37 36 13 42 37), (25, 13, 25, .twoSols 25 25 25 25 25 25 36 42 36)])]),
  (43, .split 13 43 13 [(13, 37, 13, .split 37 37 37 [(19, 13, 37, .twoSols 19 13 19 19 19 19 37 43 19), (24, 13, 25, .twoSols 24 13 43 25 24 24 43 43 25)])])
]
def l2NoDiagCerts : List (Fin 48 × Fin 48 × RefTree) := [
  (14, 15, .noSol 14 14 15),
  (14, 16, .noSol 14 14 16),
  (14, 17, .noSol 14 17 14),
  (14, 32, .noSol 32 14 14),
  (14, 33, .noSol 14 14 33),
  (14, 34, .noSol 14 14 34),
  (14, 35, .noSol 14 35 14),
  (16, 14, .noSol 14 14 16),
  (16, 15, .noSol 15 15 15),
  (16, 17, .noSol 16 16 16),
  (16, 32, .noSol 16 16 16),
  (16, 33, .noSol 16 16 16),
  (16, 34, .noSol 16 16 16),
  (16, 35, .noSol 16 16 16),
  (15, 14, .noSol 14 14 15),
  (15, 16, .noSol 15 15 15),
  (15, 17, .noSol 15 15 15),
  (15, 32, .noSol 15 15 15),
  (15, 33, .noSol 15 15 15),
  (15, 34, .noSol 15 15 15),
  (15, 35, .noSol 15 15 15),
  (17, 14, .noSol 14 17 14),
  (17, 15, .noSol 15 15 15),
  (17, 16, .noSol 16 16 16),
  (17, 32, .noSol 17 32 17),
  (17, 33, .noSol 17 17 33),
  (17, 34, .noSol 17 17 34),
  (17, 35, .noSol 35 17 17)
]
def l2Diag11Certs : List (Fin 48 × RefTree) := [
  (15, .split 12 15 15 [(12, 16, 14, .twoSols 12 14 16 12 14 16 12 15 15), (12, 17, 17, .split 15 15 15 [(14, 12, 34, .twoSols 12 14 14 12 14 14 12 15 17), (15, 12, 16, .twoSols 12 15 17 12 16 16 12 17 15)])]),
  (17, .split 12 17 17 [(12, 14, 16, .twoSols 12 14 17 12 16 17 12 17 14), (12, 15, 15, .split 15 15 15 [(14, 12, 34, .twoSols 12 14 14 12 14 14 12 15 17), (15, 12, 16, .twoSols 12 15 17 12 16 16 12 17 15)])]),
  (32, .split 32 32 12 [(14, 16, 12, .twoSols 14 12 32 16 14 32 32 32 32), (34, 34, 12, .split 32 32 32 [(16, 12, 32, .twoSols 16 16 12 16 16 12 32 34 12), (17, 12, 14, .twoSols 14 12 14 14 14 14 34 32 14)])]),
  (33, .split 12 33 33 [(12, 34, 32, .twoSols 12 32 34 12 32 34 12 33 33), (12, 35, 35, .split 33 33 35 [(16, 12, 14, .twoSols 14 12 14 14 14 14 35 33 35), (17, 12, 32, .twoSols 12 32 32 12 32 32 12 33 35)])]),
  (34, .split 34 34 12 [(16, 14, 12, .twoSols 14 12 16 14 16 16 34 34 16), (32, 32, 12, .split 32 32 32 [(16, 12, 32, .twoSols 16 16 12 16 16 12 32 34 12), (17, 12, 14, .twoSols 14 12 14 14 14 14 34 32 14)])]),
  (35, .split 12 35 35 [(12, 32, 34, .twoSols 12 32 35 12 34 35 12 35 32), (12, 33, 33, .split 33 33 35 [(16, 12, 14, .twoSols 14 12 14 14 14 14 35 33 35), (17, 12, 32, .twoSols 12 32 32 12 32 32 12 33 35)])])
]
def l2Diag12Certs : List (Fin 48 × RefTree) := [
  (14, .split 13 14 13 [(13, 16, 13, .split 14 14 16 [(14, 13, 15, .twoSols 13 14 14 13 14 16 13 15 15), (15, 13, 33, .twoSols 13 14 14 13 14 16 13 15 15)])]),
  (16, .split 13 16 13 [(13, 14, 13, .split 14 14 16 [(14, 13, 15, .twoSols 13 14 14 13 14 16 13 15 15), (15, 13, 33, .twoSols 13 14 14 13 14 16 13 15 15)])]),
  (32, .split 13 32 13 [(13, 34, 13, .split 32 32 32 [(16, 13, 35, .twoSols 13 34 34 13 34 32 13 35 35), (17, 13, 17, .twoSols 17 17 17 17 17 17 32 34 32)])]),
  (33, .split 13 33 13 [(13, 35, 13, .split 33 33 35 [(16, 13, 17, .twoSols 16 16 17 16 16 17 17 16 35), (17, 13, 35, .twoSols 17 17 17 17 17 17 33 35 17)])]),
  (34, .split 13 34 13 [(13, 32, 13, .split 32 32 32 [(16, 13, 35, .twoSols 13 34 34 13 34 32 13 35 35), (17, 13, 17, .twoSols 17 17 17 17 17 17 32 34 32)])]),
  (35, .split 13 35 13 [(13, 33, 13, .split 33 33 35 [(16, 13, 17, .twoSols 16 16 17 16 16 17 17 16 35), (17, 13, 35, .twoSols 17 17 17 17 17 17 33 35 17)])])
]

theorem check_ulCerts :
    ulCerts.all (fun (u, l, t) ↦ checkTree forbJ 4 [u, l] t) = true := by decide

theorem check_certA2 :
    checkTree forbJFull 4 [6] certA2 = true := by decide

theorem check_certH1 :
    checkTree forbJFull 4 [1] certH1 = true := by decide

theorem check_certH2 :
    checkTree forbJFull 4 [7] certH2 = true := by decide

theorem check_b2NoDiagCerts :
    b2NoDiagCerts.all (fun (x, y, t) ↦ checkTree forbNotB2Diag 4 [x, y] t) = true := by decide

theorem check_b2Diag11Certs :
    b2Diag11Certs.all (fun (m, t) ↦ checkTree (forbNotB2Keep 12) 4 [12, m] t) = true := by
  decide

theorem check_b2Diag12Certs :
    b2Diag12Certs.all (fun (m, t) ↦ checkTree (forbNotB2Keep 13) 4 [13, m] t) = true := by
  decide

theorem check_l2NoDiagCerts :
    l2NoDiagCerts.all (fun (x, y, t) ↦ checkTree forbNotL2Diag 4 [x, y] t) = true := by decide

theorem check_l2Diag11Certs :
    l2Diag11Certs.all (fun (m, t) ↦ checkTree (forbNotL2Keep 12) 4 [12, m] t) = true := by
  decide

theorem check_l2Diag12Certs :
    l2Diag12Certs.all (fun (m, t) ↦ checkTree (forbNotL2Keep 13) 4 [13, m] t) = true := by
  decide

/-! ### Orbit coverage and forcing lemmas (kernel-checked on `Fin 48`) -/

def isStrictU (i : Fin 48) : Bool := !(gl2f i).2.1 == .z0 && (gl2f i).2.2.1 == .z0
def isStrictL (i : Fin 48) : Bool := (gl2f i).2.1 == .z0 && !(gl2f i).2.2.1 == .z0

theorem full_forces_UL :
    allIdx.all (fun m ↦ !isFullB m ||
      (solsOf (fun _ ↦ false) m m m).all fun (u, v, _) ↦
        (isStrictU u && isStrictL v) || (isStrictL u && isStrictU v)) = true := by
  decide

theorem anti_forces_A2 :
    allIdx.all (fun m ↦
      !((gl2f m).1 == .z0 && (gl2f m).2.2.2 == .z0) ||
      (solsOf forbJ m m m).all fun (_, v, _) ↦ v == 6) = true := by
  decide

theorem halfZero_forces_H :
    allIdx.all (fun m ↦
      !((gl2f m).1 == .z0 && !(gl2f m).2.2.2 == .z0) ||
      (solsOf forbJ m m m).all fun (_, v, _) ↦
        v == 1 || v == 2 || v == 7 || v == 8) = true := by
  decide

theorem ul_covered (u l : Fin 48) (hu : u ∈ ([18, 24, 19, 25] : List (Fin 48)))
    (hl : isStrictL l = true) : ∃ t, (u, l, t) ∈ ulCerts := by
  have h : allIdx.all (fun a ↦ !([18, 24, 19, 25] : List (Fin 48)).elem a ||
      allIdx.all (fun b ↦ !isStrictL b || ulCerts.any (fun p ↦ p.1 == a && p.2.1 == b))) = true := by
    decide
  have h1 := List.all_eq_true.mp h u (mem_allIdx u)
  have hu' : ([18, 24, 19, 25] : List (Fin 48)).elem u = true :=
    List.elem_eq_true_of_mem hu
  simp only [hu', Bool.not_true, Bool.false_or] at h1
  have h2 := List.all_eq_true.mp h1 l (mem_allIdx l)
  simp only [hl, Bool.not_true, Bool.false_or] at h2
  obtain ⟨⟨a, b, t⟩, hmem, heq⟩ := List.any_eq_true.mp h2
  simp only [Bool.and_eq_true, beq_iff_eq] at heq
  rcases heq with ⟨rfl, rfl⟩
  exact ⟨t, hmem⟩

theorem b2NoDiag_covered (x y : Fin 48) (hx : x ∈ ([18, 24, 19, 25] : List (Fin 48)))
    (hy : isStrictU y = true) (hne : x ≠ y) : ∃ t, (x, y, t) ∈ b2NoDiagCerts := by
  have h : allIdx.all (fun a ↦ !([18, 24, 19, 25] : List (Fin 48)).elem a ||
      allIdx.all (fun b ↦ !(isStrictU b && !(a == b)) ||
        b2NoDiagCerts.any (fun p ↦ p.1 == a && p.2.1 == b))) = true := by
    decide
  have h1 := List.all_eq_true.mp h x (mem_allIdx x)
  have hx' : ([18, 24, 19, 25] : List (Fin 48)).elem x = true :=
    List.elem_eq_true_of_mem hx
  simp only [hx', Bool.not_true, Bool.false_or] at h1
  have h2 := List.all_eq_true.mp h1 y (mem_allIdx y)
  have hne' : (x == y) = false := beq_false_of_ne hne
  simp only [hy, hne', Bool.not_false, Bool.and_self, Bool.not_true, Bool.false_or] at h2
  obtain ⟨⟨a, b, t⟩, hmem, heq⟩ := List.any_eq_true.mp h2
  simp only [Bool.and_eq_true, beq_iff_eq] at heq
  rcases heq with ⟨rfl, rfl⟩
  exact ⟨t, hmem⟩

theorem l2NoDiag_covered (x y : Fin 48) (hx : x ∈ ([14, 16, 15, 17] : List (Fin 48)))
    (hy : isStrictL y = true) (hne : x ≠ y) : ∃ t, (x, y, t) ∈ l2NoDiagCerts := by
  have h : allIdx.all (fun a ↦ !([14, 16, 15, 17] : List (Fin 48)).elem a ||
      allIdx.all (fun b ↦ !(isStrictL b && !(a == b)) ||
        l2NoDiagCerts.any (fun p ↦ p.1 == a && p.2.1 == b))) = true := by
    decide
  have h1 := List.all_eq_true.mp h x (mem_allIdx x)
  have hx' : ([14, 16, 15, 17] : List (Fin 48)).elem x = true :=
    List.elem_eq_true_of_mem hx
  simp only [hx', Bool.not_true, Bool.false_or] at h1
  have h2 := List.all_eq_true.mp h1 y (mem_allIdx y)
  have hne' : (x == y) = false := beq_false_of_ne hne
  simp only [hy, hne', Bool.not_false, Bool.and_self, Bool.not_true, Bool.false_or] at h2
  obtain ⟨⟨a, b, t⟩, hmem, heq⟩ := List.any_eq_true.mp h2
  simp only [Bool.and_eq_true, beq_iff_eq] at heq
  rcases heq with ⟨rfl, rfl⟩
  exact ⟨t, hmem⟩

theorem b2Diag11_covered (m : Fin 48) (hm : isStrictU m = true)
    (hd : (gl2f m).1 ≠ .z1 ∨ (gl2f m).2.2.2 ≠ .z1) : ∃ t, (m, t) ∈ b2Diag11Certs := by
  have h : allIdx.all (fun a ↦ !(isStrictU a && (!((gl2f a).1 == .z1) || !((gl2f a).2.2.2 == .z1))) ||
      b2Diag11Certs.any (fun p ↦ p.1 == a)) = true := by decide
  have h1 := List.all_eq_true.mp h m (mem_allIdx m)
  have hd' : (!((gl2f m).1 == .z1) || !((gl2f m).2.2.2 == .z1)) = true := by
    rcases hd with h' | h' <;> simp [beq_false_of_ne h']
  simp only [hm, hd', Bool.and_self, Bool.not_true, Bool.false_or] at h1
  obtain ⟨⟨a, t⟩, hmem, heq⟩ := List.any_eq_true.mp h1
  simp only [beq_iff_eq] at heq
  subst heq
  exact ⟨t, hmem⟩

theorem b2Diag12_covered (m : Fin 48) (hm : isStrictU m = true)
    (hd : (gl2f m).1 ≠ .z1 ∨ (gl2f m).2.2.2 ≠ .z2) : ∃ t, (m, t) ∈ b2Diag12Certs := by
  have h : allIdx.all (fun a ↦ !(isStrictU a && (!((gl2f a).1 == .z1) || !((gl2f a).2.2.2 == .z2))) ||
      b2Diag12Certs.any (fun p ↦ p.1 == a)) = true := by decide
  have h1 := List.all_eq_true.mp h m (mem_allIdx m)
  have hd' : (!((gl2f m).1 == .z1) || !((gl2f m).2.2.2 == .z2)) = true := by
    rcases hd with h' | h' <;> simp [beq_false_of_ne h']
  simp only [hm, hd', Bool.and_self, Bool.not_true, Bool.false_or] at h1
  obtain ⟨⟨a, t⟩, hmem, heq⟩ := List.any_eq_true.mp h1
  simp only [beq_iff_eq] at heq
  subst heq
  exact ⟨t, hmem⟩

theorem l2Diag11_covered (m : Fin 48) (hm : isStrictL m = true)
    (hd : (gl2f m).1 ≠ .z1 ∨ (gl2f m).2.2.2 ≠ .z1) : ∃ t, (m, t) ∈ l2Diag11Certs := by
  have h : allIdx.all (fun a ↦ !(isStrictL a && (!((gl2f a).1 == .z1) || !((gl2f a).2.2.2 == .z1))) ||
      l2Diag11Certs.any (fun p ↦ p.1 == a)) = true := by decide
  have h1 := List.all_eq_true.mp h m (mem_allIdx m)
  have hd' : (!((gl2f m).1 == .z1) || !((gl2f m).2.2.2 == .z1)) = true := by
    rcases hd with h' | h' <;> simp [beq_false_of_ne h']
  simp only [hm, hd', Bool.and_self, Bool.not_true, Bool.false_or] at h1
  obtain ⟨⟨a, t⟩, hmem, heq⟩ := List.any_eq_true.mp h1
  simp only [beq_iff_eq] at heq
  subst heq
  exact ⟨t, hmem⟩

theorem l2Diag12_covered (m : Fin 48) (hm : isStrictL m = true)
    (hd : (gl2f m).1 ≠ .z1 ∨ (gl2f m).2.2.2 ≠ .z2) : ∃ t, (m, t) ∈ l2Diag12Certs := by
  have h : allIdx.all (fun a ↦ !(isStrictL a && (!((gl2f a).1 == .z1) || !((gl2f a).2.2.2 == .z2))) ||
      l2Diag12Certs.any (fun p ↦ p.1 == a)) = true := by decide
  have h1 := List.all_eq_true.mp h m (mem_allIdx m)
  have hd' : (!((gl2f m).1 == .z1) || !((gl2f m).2.2.2 == .z2)) = true := by
    rcases hd with h' | h' <;> simp [beq_false_of_ne h']
  simp only [hm, hd', Bool.and_self, Bool.not_true, Bool.false_or] at h1
  obtain ⟨⟨a, t⟩, hmem, heq⟩ := List.any_eq_true.mp h1
  simp only [beq_iff_eq] at heq
  subst heq
  exact ⟨t, hmem⟩

end ZModThree

end IntegrableSystems.Simplex.OP4FiniteFields

