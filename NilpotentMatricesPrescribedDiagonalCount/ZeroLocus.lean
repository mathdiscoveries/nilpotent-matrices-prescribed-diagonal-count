/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NilpotentMatricesPrescribedDiagonalCount.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap

/-!
# Points of the scheme of nilpotent matrices with a prescribed diagonal

The zeros of the ideal `(e_2, …, e_n)` over an extension field are the nilpotent matrices with the
prescribed trace-zero diagonal.
-/

@[expose] public section

set_option autoImplicit false

namespace NilpotentMatricesPrescribedDiagonalCount

/-- Over a field, `A ^ n = 0` iff the characteristic polynomial of `A` is `t ^ n`. -/
lemma pow_card_eq_zero_iff_charpoly {L : Type*} [Field L] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) L) : A ^ n = 0 ↔ A.charpoly = Polynomial.X ^ n := by
  constructor
  · intro h
    have h1 : IsNilpotent (Matrix.toLin' A) := ⟨n, by
      rw [← Matrix.toLin'_pow, h, map_zero]⟩
    have h2 := h1.charpoly_eq_X_pow_finrank
    rwa [← Matrix.charpoly_toLin', Module.finrank_fin_fun] at *
  · intro h
    have := A.aeval_self_charpoly
    rwa [h, map_pow, Polynomial.aeval_X] at this

/-- Specialising the variables of the generic matrix at the entries of `A` gives `A`. -/
lemma genericMatrix_map_aeval {F L : Type*} [Field F] [Field L] [Algebra F L] {n : ℕ}
    (d : Fin n → F) (A : Matrix (Fin n) (Fin n) L)
    (hA : Matrix.diag A = fun i => algebraMap F L (d i)) :
    (genericMatrix d).map
      (MvPolynomial.aeval (fun p : OffDiag n => A p.1.1 p.1.2) :
        MvPolynomial (OffDiag n) F →ₐ[F] L).toRingHom = A := by
  ext i j
  by_cases h : i = j
  · subst h
    have := congrFun hA i
    simp [genericMatrix, ← this]
  · simp [genericMatrix, h]

theorem nilpotentIdeal_zeros {F L : Type*} [Field F] [Field L] [Algebra F L] {n : ℕ}
    (d : Fin n → F) (hd : (∑ i : Fin n, d i) = 0) (A : Matrix (Fin n) (Fin n) L)
    (hA : Matrix.diag A = fun i => algebraMap F L (d i)) :
    (∀ f ∈ nilpotentIdeal d, MvPolynomial.aeval (fun p : OffDiag n => A p.1.1 p.1.2) f = 0) ↔
      A ^ n = 0 := by
  set φ : MvPolynomial (OffDiag n) F →ₐ[F] L :=
    MvPolynomial.aeval (fun p : OffDiag n => A p.1.1 p.1.2) with hφ
  have hcoeff : ∀ k, φ ((genericMatrix d).charpoly.coeff k) = A.charpoly.coeff k := by
    intro k
    conv_rhs => rw [← genericMatrix_map_aeval d A hA, Matrix.charpoly_map, Polynomial.coeff_map]
    rfl
  have hker : (∀ f ∈ nilpotentIdeal d, φ f = 0) ↔
      ∀ k : Fin (n - 1), A.charpoly.coeff k = 0 := by
    constructor
    · intro h k
      rw [← hcoeff]
      exact h _ (Ideal.subset_span ⟨k, rfl⟩)
    · intro h f hf
      have hle : nilpotentIdeal d ≤ RingHom.ker φ := by
        refine Ideal.span_le.mpr ?_
        rintro _ ⟨k, rfl⟩
        exact (hcoeff k).trans (h k)
      exact hle hf
  rw [hker, pow_card_eq_zero_iff_charpoly]
  constructor
  · intro h
    have hmonic := A.charpoly_monic
    have hdeg : A.charpoly.natDegree = n := by simp
    ext k
    rw [Polynomial.coeff_X_pow]
    rcases lt_trichotomy k n with hk | hk | hk
    · rw [if_neg hk.ne]
      by_cases hk1 : k < n - 1
      · exact h ⟨k, hk1⟩
      · have hkn : k = Fintype.card (Fin n) - 1 := by rw [Fintype.card_fin]; omega
        haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        have htr := Matrix.trace_eq_neg_charpoly_coeff A
        rw [← hkn, Matrix.trace, hA, ← map_sum, hd, map_zero] at htr
        exact neg_eq_zero.mp htr.symm
    · rw [if_pos hk, hk]
      simpa [hdeg] using hmonic.coeff_natDegree
    · rw [if_neg hk.ne', Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  · intro h k
    rw [h, Polynomial.coeff_X_pow, if_neg]
    have := k.2
    omega

end NilpotentMatricesPrescribedDiagonalCount
