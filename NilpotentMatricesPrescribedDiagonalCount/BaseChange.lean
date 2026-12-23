/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NilpotentMatricesPrescribedDiagonalCount.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Base change of the coordinate ring of `𝒩_d`

For a field extension `L / F`, `L ⊗ F[𝒩_d]` is the coordinate ring over `L` of the variety with the
same diagonal.
-/

@[expose] public section

set_option autoImplicit false

namespace NilpotentMatricesPrescribedDiagonalCount

open TensorProduct

/-- Extending the constants of the generic matrix extends its diagonal. -/
lemma genericMatrix_map_extend {F L : Type*} [Field F] [Field L] [Algebra F L] {n : ℕ}
    (d : Fin n → F) :
    (genericMatrix d).map (MvPolynomial.map (algebraMap F L)) =
      genericMatrix fun i => algebraMap F L (d i) := by
  ext1 i j
  by_cases h : i = j <;> simp [genericMatrix, h]

/-- The ideal `(e_2, …, e_n)` is compatible with extension of constants. -/
lemma nilpotentIdeal_map_extend {F L : Type*} [Field F] [Field L] [Algebra F L] {n : ℕ}
    (d : Fin n → F) :
    (nilpotentIdeal d).map (MvPolynomial.map (algebraMap F L)) =
      nilpotentIdeal fun i => algebraMap F L (d i) := by
  rw [nilpotentIdeal, nilpotentIdeal, Ideal.map_span, ← Set.range_comp]
  congr 2
  funext k
  rw [Function.comp_apply, ← genericMatrix_map_extend, Matrix.charpoly_map, Polynomial.coeff_map]

/-- `L ⊗ F[𝒩_d]` is the coordinate ring of `𝒩_d` over `L`. -/
noncomputable def coordRingBaseChange {F : Type*} (L : Type*) [Field F] [Field L] [Algebra F L]
    {n : ℕ} (d : Fin n → F) :
    L ⊗[F] NilpotentCoordRing d ≃ₐ[L] NilpotentCoordRing fun i => algebraMap F L (d i) :=
  (Algebra.TensorProduct.tensorQuotientEquiv (R := F) L (MvPolynomial (OffDiag n) F) L
    (nilpotentIdeal d)).trans <|
    Ideal.quotientEquivAlg _ _ (MvPolynomial.algebraTensorAlgEquiv F L) <| by
      rw [← nilpotentIdeal_map_extend]
      change _ = Ideal.map _ (Ideal.map (Algebra.TensorProduct.includeRight :
        MvPolynomial (OffDiag n) F →ₐ[F] L ⊗[F] MvPolynomial (OffDiag n) F).toRingHom _)
      rw [Ideal.map_map]
      congr 1
      ext x <;> simp

end NilpotentMatricesPrescribedDiagonalCount
