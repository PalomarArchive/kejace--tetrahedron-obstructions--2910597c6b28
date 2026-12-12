module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.CharacterMixedVolume
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Geometric transport and exclusion of one-dimensional supports

The characteristic invariant is transported through actual real convex hulls.
In particular, adding lattice points inside a segment cannot turn its even
characteristic mixed volume into one.
-/

@[expose] public section

noncomputable section
open scoped Pointwise
namespace IntegrableSystems.Simplex.TetrahedronPolytopes

theorem embed_injective : Function.Injective embed := by
  intro p q h
  ext i
  have hi : (p i : ℝ) = (q i : ℝ) := congrFun h i
  exact_mod_cast hi

/-- The real linear map associated to the row action of an integer matrix. -/
def realRowImage (B : Mat3) : R3 →ₗ[ℝ] R3 where
  toFun x := Matrix.vecMul x (B.map (Int.castRingHom ℝ))
  map_add' x y := Matrix.add_vecMul _ x y
  map_smul' r x := Matrix.smul_vecMul r x _

theorem realRowImage_embed (B : Mat3) (p : Z3) :
    realRowImage B (embed p) = embed (rowImage B p) := by
  ext j
  simp [realRowImage, rowImage, Matrix.vecMul, dotProduct, embed]

theorem hull_image_rowImage (B : Mat3) (A : Finset Z3) :
    hull (A.image (rowImage B)) = realRowImage B '' hull A := by
  change convexHull ℝ (embed '' _) = realRowImage B '' convexHull ℝ _
  rw [LinearMap.image_convexHull]
  congr 1
  ext x
  simp only [Finset.coe_image, Set.mem_image]
  constructor
  · rintro ⟨p, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨embed q, ⟨q, hq, rfl⟩, realRowImage_embed B q⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨rowImage B q, ⟨q, hq, rfl⟩, (realRowImage_embed B q).symm⟩

theorem characteristicMV_hull_congr (B : Fin 3 → Mat3) {A C : Finset Z3}
    (h : hull A = hull C) : characteristicMV B A = characteristicMV B C := by
  apply MV_hull_congr <;> rw [hull_image_rowImage, hull_image_rowImage, h]

theorem image_translate_rowImage (B : Mat3) (A : Finset Z3) (t : Z3) :
    ({t} + A).image (rowImage B) = {rowImage B t} + A.image (rowImage B) := by
  have hB : ∀ x y, rowImage B (x + y) = rowImage B x + rowImage B y :=
    fun x y => Matrix.add_vecMul B x y
  ext p
  simp only [Finset.mem_image, Finset.mem_add, Finset.mem_singleton]
  constructor
  · rintro ⟨_, ⟨t', ht', a, ha, rfl⟩, rfl⟩
    exact ⟨rowImage B t', congrArg (rowImage B) ht', rowImage B a,
      ⟨a, ha, rfl⟩, (hB t' a).symm⟩
  · rintro ⟨_, rfl, _, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨t + a, ⟨t, rfl, a, ha, rfl⟩, hB t a⟩

theorem characteristicMV_translate (B : Fin 3 → Mat3) (A : Finset Z3) (t : Z3) :
    characteristicMV B ({t} + A) = characteristicMV B A := by
  unfold characteristicMV
  simp only [image_translate_rowImage, MV_translate]

theorem characteristicMV_pair (B : Fin 3 → Mat3) (p q : Z3) :
    characteristicMV B {p, q} = |(segmentDet B (q - p) : ℝ)| := by
  have hpq : ({p, q} : Finset Z3) = {p} + latticeSegment (q - p) := by
    ext x
    simp [latticeSegment, Finset.mem_add, eq_comm]
  rw [hpq, characteristicMV_translate, characteristicMV_segment]

/-- A nonempty collinear finite lattice support has lattice endpoints.
This includes a singleton, with equal endpoints. -/
theorem hull_eq_segment_of_collinear {A : Finset Z3} (hA : A.Nonempty)
    (hline : Collinear ℝ (embed '' (A : Set Z3))) :
    ∃ p ∈ A, ∃ q ∈ A, hull A = segment ℝ (embed p) (embed q) := by
  obtain ⟨p₀, v, hv⟩ :=
    (collinear_iff_exists_forall_eq_smul_vadd (embed '' (A : Set Z3))).mp hline
  choose r hr using fun p : A => hv (embed p) ⟨p, p.property, rfl⟩
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image (Finset.univ : Finset A) r (by simpa using hA)
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image (Finset.univ : Finset A) r (by simpa using hA)
  let f : ℝ →ᵃ[ℝ] R3 :=
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight v).toAffineMap + AffineMap.const ℝ ℝ p₀
  have hf (p : A) : f (r p) = embed p := (hr p).symm
  refine ⟨a, a.property, b, b.property, Set.Subset.antisymm ?_ ?_⟩
  · apply convexHull_min _ (convex_segment _ _)
    rintro _ ⟨p, hp, rfl⟩
    rw [← hf a, ← hf b, ← image_segment]
    exact ⟨r ⟨p, hp⟩, Icc_subset_segment ⟨ha _ (by simp), hb _ (by simp)⟩,
      hf ⟨p, hp⟩⟩
  · exact segment_subset_convexHull ⟨a, a.property, rfl⟩ ⟨b, b.property, rfl⟩

end IntegrableSystems.Simplex.TetrahedronPolytopes
