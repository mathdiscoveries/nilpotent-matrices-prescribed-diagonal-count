/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Module.PID
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.DFinsupp

/-!
# A Jordan basis for a nilpotent operator

A nilpotent operator on a finite-dimensional space has a basis made of chains: each basis vector
is sent to the next one in its chain, and the last one of a chain is sent to zero. This follows
from the structure theorem for finitely generated torsion modules over `K[X]`.
-/

@[expose] public section

set_option autoImplicit false

namespace NilpotentMatricesPrescribedDiagonalCount

open Polynomial Module DirectSum

universe u v

/-- The basis `1, X, …, X^(m-1)` of `K[X]/(X^m)`. -/
theorem exists_basis_quotient_X_pow (K : Type u) [Field K] (m : ℕ) :
    ∃ b : Basis (Fin m) K (K[X] ⧸ (K[X] ∙ (X ^ m : K[X]))),
      ∀ a, b a = Submodule.Quotient.mk (X ^ (a : ℕ)) := by
  have hm : (X ^ m : K[X]).Monic := monic_X_pow m
  let b0 : Basis (Fin (X ^ m : K[X]).natDegree) K (AdjoinRoot (X ^ m : K[X])) :=
    AdjoinRoot.powerBasisAux' hm
  let e : AdjoinRoot (X ^ m : K[X]) ≃ₗ[K] (K[X] ⧸ (K[X] ∙ (X ^ m : K[X]))) :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun c x => by
        obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
        rw [AdjoinRoot.smul_mk]
        rfl }
  refine ⟨(b0.map e).reindex (finCongr (natDegree_X_pow m)), fun a => ?_⟩
  have h1 : b0 ((finCongr (natDegree_X_pow m)).symm a) = AdjoinRoot.mk (X ^ m) (X ^ (a : ℕ)) := by
    have := (AdjoinRoot.powerBasis' hm).basis_eq_pow ((finCongr (natDegree_X_pow m)).symm a)
    rw [AdjoinRoot.powerBasis'_gen] at this
    rw [map_pow, AdjoinRoot.mk_X]
    exact this
  rw [Basis.reindex_apply, Basis.map_apply, h1]
  rfl

/-- **Jordan basis of a nilpotent operator.** -/
theorem exists_chain_basis {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    [Module.Finite K V] (φ : Module.End K V) {m : ℕ} (hφ : φ ^ m = 0) :
    ∃ (d : ℕ) (k : Fin d → ℕ) (b : Basis (Σ i, Fin (k i)) K V),
      ∀ i (a : Fin (k i)), φ (b ⟨i, a⟩) =
        if h : (a : ℕ) + 1 < k i then b ⟨i, ⟨a + 1, h⟩⟩ else 0 := by
  classical
  have htor : Module.IsTorsion' (AEval' φ) (Submonoid.powers (X : K[X])) := by
    intro x
    obtain ⟨v, rfl⟩ := (AEval'.of φ).surjective x
    refine ⟨⟨X ^ m, m, rfl⟩, ?_⟩
    change (X ^ m : K[X]) • AEval'.of φ v = 0
    rw [AEval'.X_pow_smul_of, hφ]
    simp
  obtain ⟨d, k, ⟨e⟩⟩ := Module.torsion_by_prime_power_decomposition
    (prime_X (R := K)).irreducible htor
  choose bq hbq using fun i => exists_basis_quotient_X_pow K (k i)
  let B : Basis (Σ i, Fin (k i)) K (⨁ i : Fin d, K[X] ⧸ (K[X] ∙ (X ^ k i : K[X]))) :=
    DFinsupp.basis bq
  have hB : ∀ i a, B ⟨i, a⟩ = DirectSum.of (fun i : Fin d => K[X] ⧸ (K[X] ∙ (X ^ k i : K[X]))) i
      (Submodule.Quotient.mk (X ^ (a : ℕ))) := by
    intro i a
    rw [← hbq]
    apply B.repr.injective
    rw [B.repr_self]
    change _ = (sigmaFinsuppLequivDFinsupp K).symm
      ((DFinsupp.mapRange.linearEquiv fun i => (bq i).repr) (DFinsupp.single i (bq i a)))
    rw [DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_single, (bq i).repr_self,
      LinearEquiv.eq_symm_apply]
    exact sigmaFinsuppEquivDFinsupp_single _ _
  let b := (B.map (e.restrictScalars K).symm).map (AEval'.of φ).symm
  have hb : ∀ i a, AEval'.of φ (b ⟨i, a⟩) = e.symm (B ⟨i, a⟩) := by
    intro i a
    simp [b]
  refine ⟨d, k, b, fun i a => ?_⟩
  apply (AEval'.of φ).injective
  rw [← AEval'.X_smul_of, hb, ← map_smul, hB]
  have h1 : (X : K[X]) • DirectSum.of (fun i : Fin d => K[X] ⧸ (K[X] ∙ (X ^ k i : K[X]))) i
      (Submodule.Quotient.mk (X ^ (a : ℕ))) =
      DirectSum.of (fun i : Fin d => K[X] ⧸ (K[X] ∙ (X ^ k i : K[X]))) i
      (Submodule.Quotient.mk (X ^ ((a : ℕ) + 1))) := by
    rw [← DirectSum.of_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, pow_succ']
  rw [h1]
  split_ifs with h
  · rw [hb, hB]
  · have : (a : ℕ) + 1 = k i := by have := a.2; omega
    rw [this, (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton_self _)]
    simp

end NilpotentMatricesPrescribedDiagonalCount
