module

public import IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Multiplicative structure of the prescribed local-tetrahedron embeddings

The four literal three-by-three embeddings into six-by-six matrices preserve
multiplication and the identity. Units can therefore be cancelled in the actual
local equation. No four-simplex identity or factorization uniqueness is inferred.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.LocalTetrahedronEmbedding

open LocalTetrahedron3x3 Matrix

variable {K : Type*} [CommRing K]

/-- The four prescribed source embeddings, in increasing face order. -/
def embed (i : Fin 4) (A : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 6) (Fin 6) K :=
  ![emb123 A, emb145 A, emb246 A, emb356 A] i

/-- Each literal embedding preserves the identity matrix. -/
theorem embed_one (i : Fin 4) : embed i (1 : Matrix (Fin 3) (Fin 3) K) = 1 := by
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [embed, emb123, emb145, emb246, emb356]

set_option maxHeartbeats 2000000 in
/-- Each literal embedding preserves multiplication. -/
theorem embed_mul (i : Fin 4) (A B : Matrix (Fin 3) (Fin 3) K) :
    embed i (A * B) = embed i A * embed i B := by
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [embed, emb123, emb145, emb246, emb356, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The multiplicative map associated with each prescribed embedding. -/
def embedding (i : Fin 4) : Matrix (Fin 3) (Fin 3) K →* Matrix (Fin 6) (Fin 6) K where
  toFun := embed i
  map_one' := embed_one i
  map_mul' := embed_mul i

/-- An invertible block gives an invertible embedded factor. -/
theorem embed_isUnit (i : Fin 4) (A : Matrix (Fin 3) (Fin 3) K) (h : IsUnit A) :
    IsUnit (embed i A) := IsUnit.map (embedding i) h

/-- The middle input block can be recovered from its literal embedding. -/
theorem emb145_injective : Function.Injective (emb145 (K := K)) := by
  intro A B h
  ext i j
  have he := congrArg (fun M ↦ M (![0, 3, 4] i) (![0, 3, 4] j)) h
  fin_cases i <;> fin_cases j <;> exact he

/-- Cancel the other three input blocks to recover the second block. -/
theorem cancel_second (A B B' C D : Matrix (Fin 3) (Fin 3) K)
    (hA : IsUnit A) (hC : IsUnit C) (hD : IsUnit D)
    (h : emb356 D * emb246 C * emb145 B * emb123 A =
      emb356 D * emb246 C * emb145 B' * emb123 A) : B = B' := by
  exact emb145_injective (((embed_isUnit 3 D hD).mul (embed_isUnit 2 C hC)).mul_left_cancel
    ((embed_isUnit 0 A hA).mul_right_cancel h))

end IntegrableSystems.Simplex.TrackT.LocalTetrahedronEmbedding
