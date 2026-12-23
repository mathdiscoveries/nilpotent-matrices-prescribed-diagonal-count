/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NilpotentMatricesPrescribedDiagonalCount.Consequences
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Conjugation by diagonal matrices

For a generic diagonal `d`, only scalar matrices fix a nilpotent matrix with diagonal `d` under
conjugation. Burnside's lemma then counts the classes.
-/

@[expose] public section

set_option autoImplicit false

namespace NilpotentMatricesPrescribedDiagonalCount

/-- The invertible diagonal matrix with entries `t`. -/
def torusUnit {K : Type*} [Field K] {n : ℕ} (t : Fin n → Kˣ) : (Matrix (Fin n) (Fin n) K)ˣ where
  val := Matrix.diagonal fun i => (t i : K)
  inv := Matrix.diagonal fun i => ((t i)⁻¹ : K)
  val_inv := by simp [Matrix.diagonal_mul_diagonal]
  inv_val := by simp [Matrix.diagonal_mul_diagonal]

/-- Conjugation of `A` by the diagonal matrix `t`. -/
def torusAct {K : Type*} [Field K] {n : ℕ} (t : Fin n → Kˣ) (A : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal (fun i => (t i : K)) * A * Matrix.diagonal (fun i => ((t i)⁻¹ : K))

lemma torusAct_apply {K : Type*} [Field K] {n : ℕ} (t : Fin n → Kˣ)
    (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    torusAct t A i j = t i * A i j * (t j : K)⁻¹ := by
  simp [torusAct, Matrix.mul_diagonal, Matrix.diagonal_mul]

lemma torusAct_pow {K : Type*} [Field K] {n : ℕ} (t : Fin n → Kˣ)
    (A : Matrix (Fin n) (Fin n) K) (k : ℕ) : torusAct t A ^ k = torusAct t (A ^ k) :=
  Units.conj_pow (torusUnit t) A k

lemma torusAct_eq_zero {K : Type*} [Field K] {n : ℕ} (t : Fin n → Kˣ)
    (A : Matrix (Fin n) (Fin n) K) : torusAct t A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have := congrFun (congrFun h i) j
    rw [torusAct_apply] at this
    simpa using this
  · rintro rfl
    simp [torusAct]

lemma torusAct_diag {K : Type*} [Field K] {n : ℕ} (t : Fin n → Kˣ)
    (A : Matrix (Fin n) (Fin n) K) : Matrix.diag (torusAct t A) = Matrix.diag A := by
  ext i
  rw [Matrix.diag_apply, torusAct_apply, Matrix.diag_apply]
  field_simp

theorem torusConj_preserves {K : Type*} [Field K] {n : ℕ} {A B : Matrix (Fin n) (Fin n) K}
    (h : TorusConj A B) :
    (B ^ n = 0 ↔ A ^ n = 0) ∧ Matrix.diag B = Matrix.diag A := by
  obtain ⟨t, rfl⟩ := h
  change (torusAct t A ^ n = 0 ↔ _) ∧ Matrix.diag (torusAct t A) = _
  rw [torusAct_pow, torusAct_eq_zero, torusAct_diag]
  exact ⟨Iff.rfl, rfl⟩

theorem generic_diag_torus_free {K : Type*} [Field K] {n : ℕ} (d : Fin n → K)
    (hg : IsGenericDiag d) (A : Matrix (Fin n) (Fin n) K) (hA : A ^ n = 0)
    (hdiag : Matrix.diag A = d) (t : Fin n → Kˣ) :
    Matrix.diagonal (fun i => (t i : K)) * A * Matrix.diagonal (fun i => ((t i)⁻¹ : K)) = A ↔
      ∀ i j, t i = t j := by
  classical
  change torusAct t A = A ↔ _
  constructor
  · intro h i₀ j₀
    by_contra hne
    have hz : ∀ i j, t i ≠ t j → A i j = 0 := by
      intro i j hij
      have h1 := congrFun (congrFun h i) j
      rw [torusAct_apply] at h1
      by_contra hAij
      apply hij
      ext
      have h2 : (t i : K) * A i j = A i j * t j := by
        have := congrArg (· * (t j : K)) h1
        simpa [mul_assoc] using this
      rw [mul_comm] at h2
      exact mul_left_cancel₀ hAij h2
    let S : Finset (Fin n) := Finset.univ.filter fun i => t i = t i₀
    let P : Matrix (Fin n) (Fin n) K := Matrix.diagonal fun i => if t i = t i₀ then 1 else 0
    have hcomm : Commute P A := by
      change P * A = A * P
      ext i j
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hij : t i = t j
      · rw [hij, mul_comm]
      · rw [hz i j hij]; simp
    have hnil : IsNilpotent (P * A) := hcomm.isNilpotent_mul_left ⟨n, hA⟩
    have htr : Matrix.trace (P * A) = 0 := (Matrix.isNilpotent_trace_of_isNilpotent hnil).eq_zero
    have hsum : ∑ i ∈ S, d i = 0 := by
      rw [← htr, Matrix.trace, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.diagonal_mul, ← hdiag, Matrix.diag_apply]
      split_ifs <;> simp
    refine hg.2 S ⟨i₀, by simp [S]⟩ (fun hS => hne ?_) hsum
    have : j₀ ∈ S := hS ▸ Finset.mem_univ _
    exact (Finset.mem_filter.mp this).2.symm
  · intro h
    ext i j
    rw [torusAct_apply, h i j]
    field_simp

/-- The torus `(Kˣ)ⁿ` acts on the nilpotent matrices with diagonal `d` by conjugation. -/
@[reducible] def torusMulAction {K : Type*} [Field K] {n : ℕ} (d : Fin n → K) :
    MulAction (Fin n → Kˣ)
      {A : Matrix (Fin n) (Fin n) K // A ^ n = 0 ∧ Matrix.diag A = d} where
  smul t A := ⟨torusAct t A.1, by
    rw [torusAct_pow, torusAct_eq_zero, torusAct_diag]; exact A.2⟩
  one_smul A := Subtype.ext (by
    change torusAct 1 A.1 = A.1
    ext i j; simp [torusAct_apply])
  mul_smul s t A := Subtype.ext (by
    change torusAct (s * t) A.1 = torusAct s (torusAct t A.1)
    ext i j
    simp only [torusAct_apply, Pi.mul_apply, Units.val_mul, mul_inv]
    ring)

theorem generic_diag_torus_orbit_count (K : Type*) [Field K] [Fintype K]
    {n : ℕ} (hn : 1 ≤ n) (d : Fin n → K) (hg : IsGenericDiag d) :
    (Nat.card (Quot fun A B : {A : Matrix (Fin n) (Fin n) K // A ^ n = 0 ∧ Matrix.diag A = d} =>
        TorusConj A.1 B.1) : ℤ) =
      (Fintype.card K : ℤ) ^ Nat.choose (n - 1) 2 *
        (treeInversionPoly n).eval (Fintype.card K : ℤ) := by
  classical
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  let Y := {A : Matrix (Fin n) (Fin n) K // A ^ n = 0 ∧ Matrix.diag A = d}
  letI : MulAction (Fin n → Kˣ) Y := torusMulAction d
  have hsmul : ∀ (t : Fin n → Kˣ) (A : Y), (t • A).1 = torusAct t A.1 := fun _ _ => rfl
  -- the quotient is the orbit space
  have hquot : Nat.card (Quot fun A B : Y => TorusConj A.1 B.1) =
      Fintype.card (MulAction.orbitRel.Quotient (Fin n → Kˣ) Y) := by
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Quot.congrRight fun A B => ?_)
    change TorusConj A.1 B.1 ↔ A ∈ MulAction.orbit (Fin n → Kˣ) B
    rw [MulAction.mem_orbit_symm]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, Subtype.ext ht.symm⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, (congrArg Subtype.val ht).symm⟩
  -- Burnside's lemma
  have hfix : ∀ t : Fin n → Kˣ, Fintype.card (MulAction.fixedBy Y t) =
      if ∀ i j, t i = t j then Fintype.card Y else 0 := by
    intro t
    have hiff : ∀ A : Y, A ∈ MulAction.fixedBy Y t ↔ ∀ i j, t i = t j := fun A => by
      rw [MulAction.mem_fixedBy, Subtype.ext_iff, hsmul]
      exact generic_diag_torus_free d hg A.1 A.2.1 A.2.2 t
    split_ifs with h
    · exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun A => (hiff A).mpr h)
    · rw [Fintype.card_eq_zero_iff]
      exact ⟨fun A => h ((hiff A.1).mp A.2)⟩
  have hscalar : (Finset.univ.filter fun t : Fin n → Kˣ => ∀ i j, t i = t j).card =
      Fintype.card K - 1 := by
    rw [← Fintype.card_units, ← Finset.card_univ]
    refine (Finset.card_bij (fun c _ => fun _ : Fin n => c) ?_ ?_ ?_).symm
    · intro c _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩
    · intro a _ b _ hab
      exact congrFun hab ⟨0, by omega⟩
    · intro t ht
      exact ⟨t ⟨0, by omega⟩, Finset.mem_univ _,
        funext fun i => (Finset.mem_filter.mp ht).2 _ _⟩
  have hb := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Fin n → Kˣ) Y
  simp only [hfix] at hb
  rw [← Finset.sum_filter, Finset.sum_const, hscalar, smul_eq_mul, ← hquot, Fintype.card_fun,
    Fintype.card_units, Fintype.card_fin] at hb
  have hY : (Fintype.card Y : ℤ) = prescribedDiagNilpotentCount K d := by
    unfold prescribedDiagNilpotentCount
    exact_mod_cast Fintype.card_congr (Equiv.refl _)
  have hbZ := congrArg (Nat.cast : ℕ → ℤ) hb
  push_cast [Nat.cast_sub (show 1 ≤ Fintype.card K by omega)] at hbZ
  rw [hY, generic_diag_formula K hn d hg] at hbZ
  have hq1 : ((Fintype.card K : ℤ) - 1) ≠ 0 := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel] at hbZ ⊢
  apply mul_right_cancel₀ (pow_ne_zero (m + 1) hq1)
  rw [← hbZ]
  ring

end NilpotentMatricesPrescribedDiagonalCount
