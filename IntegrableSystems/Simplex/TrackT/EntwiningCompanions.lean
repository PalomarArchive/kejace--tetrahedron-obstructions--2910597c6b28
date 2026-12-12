module

public import IntegrableSystems.Simplex.TrackT.EntwiningTetrahedron

/-!
# Total companion relations and an existing group-map instance

Kassotakis, arXiv:2410.06888, §4, defines companions by exchanging
one input coordinate with its corresponding output. Here the carrier
is an arbitrary set, and every companion is a total function satisfying
the exact graph equivalence. Birational generic existence is not assumed
to supply such a total function.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.EntwiningCompanions

open RefactorizationPrinciple GroupTetrahedronMaps EntwiningTetrahedron

variable {X : Type*}

/-- Exchange the first input/output coordinates in the graph of a triple map. -/
def Companion1 (T C : Triple X → Triple X) : Prop :=
  ∀ x y z u v w, T (x, y, z) = (u, v, w) ↔ C (u, y, z) = (x, v, w)

/-- Exchange the second input/output coordinates in the graph of a triple map. -/
def Companion2 (T C : Triple X → Triple X) : Prop :=
  ∀ x y z u v w, T (x, y, z) = (u, v, w) ↔ C (x, v, z) = (u, y, w)

/-- Exchange the third input/output coordinates in the graph of a triple map. -/
def Companion3 (T C : Triple X → Triple X) : Prop :=
  ∀ x y z u v w, T (x, y, z) = (u, v, w) ↔ C (x, y, w) = (u, v, z)

/-- The exact graph equivalence for a total inverse, including both inverse directions. -/
def Inverse (T I : Triple X → Triple X) : Prop := ∀ p q, T p = q ↔ I q = p

/-- Total third companions, when they exist, are determined by the original graph. -/
theorem companion3_unique (T C D : Triple X → Triple X)
    (hC : Companion3 T C) (hD : Companion3 T D) : C = D := by
  funext q
  rcases q with ⟨x, y, w⟩
  have ht := (hC x y (C (x, y, w)).2.2 (C (x, y, w)).1
    (C (x, y, w)).2.1 w).mpr rfl
  exact ((hD _ _ _ _ _ _).mp ht).symm

section Group

variable {G : Type*} [Group G]

/-- The total inverse of the existing group map `mapT1`. -/
def mapT1Inverse (q : Triple G) : Triple G :=
  (q.2.1, q.1, q.1⁻¹ * q.2.2 * q.2.1)

/-- The third companion of the existing group map `mapT1`. -/
def mapT1Companion3 (q : Triple G) : Triple G :=
  (q.2.1, q.1, q.2.1⁻¹ * q.2.2 * q.1)

/-- The total inverse of that third companion. -/
def mapT1Companion3Inverse (q : Triple G) : Triple G :=
  (q.2.1, q.1, q.1 * q.2.2 * q.2.1⁻¹)

/-- The inverse formula is valid as an exact graph equivalence on every group. -/
theorem mapT1_inverse : Inverse (mapT1 (G := G)) mapT1Inverse := by
  rintro ⟨x, y, z⟩ ⟨u, v, w⟩
  simp only [mapT1, mapT1Inverse, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl, rfl⟩
    simp [mul_assoc]
  · rintro ⟨rfl, rfl, rfl⟩
    simp [mul_assoc]

/-- The third companion formula has exactly the source's input/output relation. -/
theorem mapT1_companion3 : Companion3 (mapT1 (G := G)) mapT1Companion3 := by
  intro x y z u v w
  simp only [mapT1, mapT1Companion3, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl, rfl⟩
    simp [mul_assoc]
  · rintro ⟨rfl, rfl, rfl⟩
    simp [mul_assoc]

/-- The third companion is itself bijective, with the displayed total inverse. -/
theorem mapT1_companion3_inverse :
    Inverse (mapT1Companion3 (G := G)) mapT1Companion3Inverse := by
  rintro ⟨x, y, z⟩ ⟨u, v, w⟩
  simp only [mapT1Companion3, mapT1Companion3Inverse, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl, rfl⟩
    simp [mul_assoc]
  · rintro ⟨rfl, rfl, rfl⟩
    simp [mul_assoc]

/-- On a nontrivial group no total first companion of this map exists. -/
theorem mapT1_no_companion1 [Nontrivial G] :
    ¬ ∃ C : Triple G → Triple G, Companion1 mapT1 C := by
  rintro ⟨C, hC⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have h1 := (hC 1 1 1 1 1 1).mp (by simp [mapT1])
  have h2 := (hC g 1 1 1 g g⁻¹).mp (by simp [mapT1])
  exact hg (congrArg Prod.fst (h2.symm.trans h1))

/-- On a nontrivial group no total second companion of this map exists. -/
theorem mapT1_no_companion2 [Nontrivial G] :
    ¬ ∃ C : Triple G → Triple G, Companion2 mapT1 C := by
  rintro ⟨C, hC⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have h1 := (hC 1 1 1 1 1 1).mp (by simp [mapT1])
  have h2 := (hC 1 g 1 g 1 g).mp (by simp [mapT1])
  exact hg (congrArg Prod.fst (h2.symm.trans h1))

/-- The available third companion satisfies source §4 equation `en2` on every group. -/
theorem mapT1_entwining_en2 :
    Entwining (mapT1Companion3 (G := G)) mapT1Companion3 mapT1Companion3 mapT1 := by
  intro s
  funext i
  fin_cases i <;>
    simp [EntwiningTetrahedron.leftPath, EntwiningTetrahedron.rightPath,
      step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
      mapT1, mapT1Companion3]
  all_goals group

/-- The inverse maps satisfy the matching inverse equation `enn2` in the source appendix. -/
theorem mapT1_entwining_enn2 :
    Entwining (mapT1Companion3Inverse (G := G)) mapT1Companion3Inverse
      mapT1Companion3Inverse mapT1Inverse := by
  intro s
  funext i
  fin_cases i <;>
    simp [EntwiningTetrahedron.leftPath, EntwiningTetrahedron.rightPath,
      step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
      mapT1Inverse, mapT1Companion3Inverse]
  all_goals group

end Group

end IntegrableSystems.Simplex.TrackT.EntwiningCompanions
