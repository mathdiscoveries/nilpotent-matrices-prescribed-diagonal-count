/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NilpotentMatricesPrescribedDiagonalCount.Main
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Further consequences of the set-partition formula

The formula in its printed form, the degree and leading coefficient for every `n ≥ 1` and
trace-zero `d`, and the dependence of the count on the zero-sum partitions: invariance, strict
monotonicity, and a lower bound over trace-zero diagonals with equality exactly for generic ones.
-/

@[expose] public section

set_option autoImplicit false

namespace NilpotentMatricesPrescribedDiagonalCount

open Polynomial

/-- The summand of the counting formula at the set partition `σ`. -/
noncomputable def partTerm (q : ℤ) {n : ℕ} (σ : Finpartition (Finset.univ : Finset (Fin n))) : ℤ :=
  q ^ Nat.choose (n - 1) 2 *
    (q ^ (σ.parts.card - 1) * ∏ C ∈ σ.parts, (connGraphPoly C.card).eval q)

lemma partTerm_pos {q n : ℕ} (hq : 2 ≤ q) (σ : Finpartition (Finset.univ : Finset (Fin n))) :
    0 < partTerm (q : ℤ) σ := by
  unfold partTerm
  refine mul_pos (pow_pos (by omega) _) (mul_pos (pow_pos (by omega) _) ?_)
  exact Finset.prod_pos fun C hC =>
    connGraphPoly_eval_pos (σ.nonempty_of_mem_parts hC).card_pos hq

lemma count_eq_sum_partTerm (K : Type*) [Field K] [Fintype K] {n : ℕ} (hn : 1 ≤ n)
    (d : Fin n → K) :
    open Classical in
    (prescribedDiagNilpotentCount K d : ℤ) =
      ∑ σ : Finpartition (Finset.univ : Finset (Fin n)) with IsZeroSumPartition d σ,
        partTerm (Fintype.card K : ℤ) σ := by
  classical
  rw [prescribed_diag_set_partition_formula K hn d]
  unfold prescribedDiagPoly
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_finsetSum, Polynomial.eval_prod, Finset.mul_sum, partTerm]

/-- The partition of `Fin n` with a single block. -/
def oneBlock {n : ℕ} (hn : 1 ≤ n) : Finpartition (Finset.univ : Finset (Fin n)) :=
  Finpartition.indiscrete
    (Finset.nonempty_iff_ne_empty.mp ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)

lemma oneBlock_parts {n : ℕ} (hn : 1 ≤ n) : (oneBlock hn).parts = {Finset.univ} := rfl

lemma isZeroSumPartition_oneBlock {K : Type*} [AddCommMonoid K] {n : ℕ} (hn : 1 ≤ n)
    {d : Fin n → K} (hd : (∑ i : Fin n, d i) = 0) : IsZeroSumPartition d (oneBlock hn) := by
  intro C hC
  rw [oneBlock_parts, Finset.mem_singleton] at hC
  rw [hC]; exact hd

lemma eq_oneBlock_of_generic {K : Type*} [AddCommMonoid K] {n : ℕ} (hn : 1 ≤ n)
    {d : Fin n → K} (hg : IsGenericDiag d)
    {σ : Finpartition (Finset.univ : Finset (Fin n))} (hσ : IsZeroSumPartition d σ) :
    σ = oneBlock hn := by
  have hall : ∀ C ∈ σ.parts, C = Finset.univ := fun C hC => by
    by_contra h
    exact hg.2 C (σ.nonempty_of_mem_parts hC) h (hσ C hC)
  have hne : (Finset.univ : Finset (Fin n)) ≠ ⊥ :=
    Finset.nonempty_iff_ne_empty.mp ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨D, hD⟩ := σ.parts_nonempty hne
  ext C
  rw [oneBlock_parts, Finset.mem_singleton]
  refine ⟨hall C, fun h => ?_⟩
  have hCD : C = D := h.trans (hall D hD).symm
  exact hCD.symm ▸ hD

lemma partTerm_oneBlock (q : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    partTerm q (oneBlock hn) =
      q ^ Nat.choose (n - 1) 2 * (q - 1) ^ (n - 1) * (treeInversionPoly n).eval q := by
  unfold partTerm
  rw [oneBlock_parts]
  simp only [Finset.card_singleton, Nat.sub_self, pow_zero, one_mul, Finset.prod_singleton,
    Finset.card_univ, Fintype.card_fin]
  rw [connGraphPoly_eq_treeInversionPoly hn]
  simp [mul_assoc]

/-- For a generic diagonal only the one-block partition contributes. -/
lemma prescribedDiagPoly_of_generic {K : Type*} [AddCommMonoid K] {n : ℕ} (hn : 1 ≤ n)
    {d : Fin n → K} (hg : IsGenericDiag d) :
    prescribedDiagPoly d = X ^ Nat.choose (n - 1) 2 * connGraphPoly n := by
  classical
  unfold prescribedDiagPoly
  have hfilt : (Finset.univ.filter fun σ : Finpartition (Finset.univ : Finset (Fin n)) =>
      IsZeroSumPartition d σ) = {oneBlock hn} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨eq_oneBlock_of_generic hn hg, fun h => h ▸ isZeroSumPartition_oneBlock hn hg.1⟩
  rw [hfilt, Finset.sum_singleton, oneBlock_parts]
  simp

lemma prescribedDiagPoly_zero {K : Type*} [AddCommMonoid K] {n : ℕ} :
    prescribedDiagPoly (0 : Fin n → K) = zeroDiagPoly n := by
  classical
  unfold prescribedDiagPoly zeroDiagPoly
  congr 1
  refine Finset.sum_congr (Finset.filter_true_of_mem fun σ _ C _ => ?_) fun _ _ => rfl
  simp

theorem no_zeroSumPartition_of_trace_ne_zero {K : Type*} [Field K] {n : ℕ} (d : Fin n → K)
    (hd : (∑ i : Fin n, d i) ≠ 0) (σ : Finpartition (Finset.univ : Finset (Fin n))) :
    ¬ IsZeroSumPartition d σ := by
  intro hσ
  apply hd
  have h : ∑ i ∈ σ.parts.biUnion id, d i = ∑ C ∈ σ.parts, ∑ i ∈ id C, d i :=
    Finset.sum_biUnion σ.disjoint
  rw [σ.biUnion_parts] at h
  rw [h]
  exact Finset.sum_eq_zero fun C hC => hσ C hC

lemma literal_exponent {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℤ) ^ 2 - 3 * n) / 2 + 1 = (Nat.choose (n - 1) 2 : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h : ∀ m : ℕ, 2 * (Nat.choose m 2 : ℤ) = m * (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right]
      push_cast
      linear_combination ih
  have h2 : (((m + 1 : ℕ) : ℤ) ^ 2 - 3 * ((m + 1 : ℕ) : ℤ)) =
      2 * ((Nat.choose m 2 : ℤ) - 1) := by
    push_cast
    linear_combination - h m
  rw [h2, Int.mul_ediv_cancel_left _ two_ne_zero, Nat.add_sub_cancel]
  ring

theorem prescribed_diag_literal_formula (K : Type*) [Field K] [Fintype K]
    {n : ℕ} (hn : 1 ≤ n) (d : Fin n → K) :
    open Classical in
    (prescribedDiagNilpotentCount K d : ℚ) =
      (Fintype.card K : ℚ) ^ (((n : ℤ) ^ 2 - 3 * n) / 2) *
        ∑ σ : Finpartition (Finset.univ : Finset (Fin n)) with IsZeroSumPartition d σ,
          ∏ C ∈ σ.parts,
            ((Fintype.card K : ℚ) *
              (((connGraphPoly C.card).eval (Fintype.card K : ℤ) : ℤ) : ℚ)) := by
  classical
  have hq : (Fintype.card K : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcast : (prescribedDiagNilpotentCount K d : ℚ) =
      ((prescribedDiagNilpotentCount K d : ℤ) : ℚ) := by push_cast; rfl
  rw [hcast, count_eq_sum_partTerm K hn d, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hne : (Finset.univ : Finset (Fin n)) ≠ ⊥ :=
    Finset.nonempty_iff_ne_empty.mp ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hpos : 1 ≤ σ.parts.card := (σ.parts_nonempty hne).card_pos
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  unfold partTerm
  push_cast
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  rw [← zpow_natCast, ← literal_exponent hn, zpow_add₀ hq, zpow_one, mul_assoc]
  congr 1
  rw [← pow_succ']
  congr 1
  omega

theorem treeInversionPoly_values :
    treeInversionPoly 1 = 1 ∧ treeInversionPoly 2 = 1 ∧
      treeInversionPoly 3 = Polynomial.X + 2 := by
  have hX : (X - 1 : Polynomial ℤ) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  have h1 := connGraphPoly_eq_treeInversionPoly (m := 1) le_rfl
  have h2 := connGraphPoly_eq_treeInversionPoly (m := 2) (by norm_num)
  have h3 := connGraphPoly_eq_treeInversionPoly (m := 3) (by norm_num)
  rw [connGraphPoly_one] at h1
  rw [connGraphPoly_two] at h2
  rw [connGraphPoly_three] at h3
  refine ⟨by simpa using h1.symm, ?_, ?_⟩
  · apply mul_left_cancel₀ hX
    simpa using h2.symm
  · exact (mul_left_cancel₀ (pow_ne_zero 2 hX) h3).symm

theorem prescribedDiagPoly_natDegree_leadingCoeff {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (d : Fin n → K) (hd : (∑ i : Fin n, d i) = 0) :
    open Classical in
    (prescribedDiagPoly d).natDegree = (n - 1) ^ 2 ∧
      (prescribedDiagPoly d).leadingCoeff = if n = 2 ∧ d = 0 then 2 else 1 := by
  classical
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
    · have h0 : d = 0 := by
        ext i
        rw [Subsingleton.elim i 0]
        simpa using hd
      rw [h0, prescribedDiagPoly_zero, zeroDiagPoly_one]
      simp
    · by_cases h0 : d = 0
      · rw [h0, prescribedDiagPoly_zero, zeroDiagPoly_two]
        have h : (2 * X - 1 : Polynomial ℤ) = C 2 * X + C (-1) := by
          simp [sub_eq_add_neg]
        rw [h, Polynomial.natDegree_linear two_ne_zero, Polynomial.leadingCoeff_linear two_ne_zero]
        simp
      · rw [Fin.sum_univ_two] at hd
        have h01 : d 0 ≠ 0 := fun h => h0 (by
          ext i; fin_cases i
          · simpa using h
          · simpa [h] using hd)
        have h11 : d 1 ≠ 0 := fun h => h01 (by simpa [h] using hd)
        have hg : IsGenericDiag d := by
          refine ⟨by rw [Fin.sum_univ_two]; exact hd, fun S hS hSne => ?_⟩
          have hcases : S = {0} ∨ S = {1} := by
            revert S; decide
          rcases hcases with rfl | rfl
          · simpa using h01
          · simpa using h11
        rw [prescribedDiagPoly_of_generic (by norm_num) hg, connGraphPoly_two]
        have h : (X - 1 : Polynomial ℤ) = X - C 1 := by simp
        have hc : Nat.choose (2 - 1) 2 = 0 := rfl
        rw [hc, pow_zero, one_mul, h, Polynomial.natDegree_X_sub_C, Polynomial.leadingCoeff_X_sub_C]
        simp [h0]
  · obtain ⟨h1, h2⟩ := prescribedDiagPoly_degree_and_monic h3 d hd
    refine ⟨Polynomial.natDegree_eq_of_degree_eq_some h1, ?_⟩
    rw [h2.leadingCoeff, if_neg]
    omega

theorem generic_diag_formula_connGraph (K : Type*) [Field K] [Fintype K]
    {n : ℕ} (hn : 1 ≤ n) (d : Fin n → K) (hg : IsGenericDiag d) :
    (prescribedDiagNilpotentCount K d : ℤ) =
      (Fintype.card K : ℤ) ^ Nat.choose (n - 1) 2 *
        (connGraphPoly n).eval (Fintype.card K : ℤ) := by
  rw [prescribed_diag_set_partition_formula K hn d, prescribedDiagPoly_of_generic hn hg]
  simp

theorem prescribed_diag_partition_invariance {K₁ K₂ : Type*} [Field K₁] [Fintype K₁]
    [Field K₂] [Fintype K₂] {n : ℕ} (hn : 1 ≤ n) (d₁ : Fin n → K₁) (d₂ : Fin n → K₂)
    (hcard : Fintype.card K₁ = Fintype.card K₂)
    (h : ∀ σ : Finpartition (Finset.univ : Finset (Fin n)),
      IsZeroSumPartition d₁ σ ↔ IsZeroSumPartition d₂ σ) :
    prescribedDiagNilpotentCount K₁ d₁ = prescribedDiagNilpotentCount K₂ d₂ := by
  classical
  have hZ : (prescribedDiagNilpotentCount K₁ d₁ : ℤ) = prescribedDiagNilpotentCount K₂ d₂ := by
    rw [count_eq_sum_partTerm K₁ hn d₁, count_eq_sum_partTerm K₂ hn d₂, hcard]
    exact Finset.sum_congr (Finset.filter_congr fun σ _ => h σ) fun _ _ => rfl
  exact_mod_cast hZ

theorem prescribed_diag_perm_invariance (K : Type*) [Field K] [Fintype K] {n : ℕ}
    (d : Fin n → K) (π : Equiv.Perm (Fin n)) :
    prescribedDiagNilpotentCount K (d ∘ π) = prescribedDiagNilpotentCount K d := by
  classical
  unfold prescribedDiagNilpotentCount
  refine (Fintype.card_congr
    ((Matrix.reindexAlgEquiv K K π.symm).toEquiv.subtypeEquiv fun A => ?_)).symm
  have hpow : (Matrix.reindexAlgEquiv K K π.symm A) ^ n = 0 ↔ A ^ n = 0 := by
    rw [← map_pow, map_eq_zero_iff _ (Matrix.reindexAlgEquiv K K π.symm).injective]
  refine and_congr hpow.symm ⟨fun h => ?_, fun h => ?_⟩
  · ext i
    simp [← h, Matrix.diag]
  · ext i
    have := congrFun h (π.symm i)
    simpa [Matrix.diag] using this

theorem prescribed_diag_smul_invariance (K : Type*) [Field K] [Fintype K] {n : ℕ}
    (d : Fin n → K) {c : K} (hc : c ≠ 0) :
    prescribedDiagNilpotentCount K (c • d) = prescribedDiagNilpotentCount K d := by
  classical
  unfold prescribedDiagNilpotentCount
  refine (Fintype.card_congr
    ((MulAction.toPerm (Units.mk0 c hc)).subtypeEquiv fun A => ?_)).symm
  have hs : (MulAction.toPerm (Units.mk0 c hc)) A = c • A := rfl
  rw [hs, smul_pow, smul_eq_zero_iff_right (pow_ne_zero n hc), Matrix.diag_smul]
  exact and_congr Iff.rfl (smul_right_injective _ hc).eq_iff.symm

theorem prescribed_diag_strict_mono (K : Type*) [Field K] [Fintype K] {n : ℕ} (hn : 1 ≤ n)
    (d d' : Fin n → K)
    (hsub : ∀ σ : Finpartition (Finset.univ : Finset (Fin n)),
      IsZeroSumPartition d σ → IsZeroSumPartition d' σ)
    (hne : ∃ σ : Finpartition (Finset.univ : Finset (Fin n)),
      IsZeroSumPartition d' σ ∧ ¬ IsZeroSumPartition d σ) :
    prescribedDiagNilpotentCount K d < prescribedDiagNilpotentCount K d' := by
  classical
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  obtain ⟨σ, hσ', hσ⟩ := hne
  have hZ : (prescribedDiagNilpotentCount K d : ℤ) < prescribedDiagNilpotentCount K d' := by
    rw [count_eq_sum_partTerm K hn d, count_eq_sum_partTerm K hn d']
    refine Finset.sum_lt_sum_of_subset (i := σ) ?_ ?_ ?_ (partTerm_pos hq2 σ)
      fun τ _ _ => (partTerm_pos hq2 τ).le
    · intro τ hτ
      rw [Finset.mem_filter] at hτ ⊢
      exact ⟨hτ.1, hsub τ hτ.2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ'⟩
    · exact fun h => hσ (Finset.mem_filter.mp h).2
  exact_mod_cast hZ

/-- A trace-zero diagonal that is not generic has a zero-sum partition other than the one-block
partition. -/
lemma exists_zeroSum_ne_oneBlock {K : Type*} [AddCommGroup K] {n : ℕ} (hn : 1 ≤ n)
    {d : Fin n → K} (hd : (∑ i : Fin n, d i) = 0) (hg : ¬ IsGenericDiag d) :
    ∃ σ : Finpartition (Finset.univ : Finset (Fin n)),
      IsZeroSumPartition d σ ∧ σ ≠ oneBlock hn := by
  classical
  have : ∃ S : Finset (Fin n), S.Nonempty ∧ S ≠ Finset.univ ∧ ∑ i ∈ S, d i = 0 := by
    by_contra hcon
    push Not at hcon
    exact hg ⟨hd, hcon⟩
  obtain ⟨S, hS, hSne, hsum⟩ := this
  have hSc : Sᶜ ≠ (⊥ : Finset (Fin n)) := by
    intro h
    exact hSne (Finset.compl_eq_empty_iff S |>.mp h)
  let σ : Finpartition (Finset.univ : Finset (Fin n)) :=
    (Finpartition.indiscrete (Finset.nonempty_iff_ne_empty.mp hS)).extend hSc
      disjoint_compl_right (sup_compl_eq_top)
  have hparts : σ.parts = {Sᶜ, S} := rfl
  refine ⟨σ, fun C hC => ?_, fun h => ?_⟩
  · rw [hparts, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · have := Finset.sum_add_sum_compl S d
      rw [hsum, hd, zero_add] at this
      exact this
    · exact hsum
  · have hmem : S ∈ (oneBlock hn).parts := by rw [← h, hparts]; simp
    rw [oneBlock_parts, Finset.mem_singleton] at hmem
    exact hSne hmem

theorem prescribed_diag_ge_generic (K : Type*) [Field K] [Fintype K] {n : ℕ} (hn : 1 ≤ n)
    (d : Fin n → K) (hd : (∑ i : Fin n, d i) = 0) :
    (Fintype.card K : ℤ) ^ Nat.choose (n - 1) 2 * ((Fintype.card K : ℤ) - 1) ^ (n - 1) *
        (treeInversionPoly n).eval (Fintype.card K : ℤ) ≤ prescribedDiagNilpotentCount K d ∧
      ((prescribedDiagNilpotentCount K d : ℤ) =
        (Fintype.card K : ℤ) ^ Nat.choose (n - 1) 2 * ((Fintype.card K : ℤ) - 1) ^ (n - 1) *
          (treeInversionPoly n).eval (Fintype.card K : ℤ) ↔ IsGenericDiag d) := by
  classical
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hmem : oneBlock hn ∈ Finset.univ.filter
      (fun σ : Finpartition (Finset.univ : Finset (Fin n)) => IsZeroSumPartition d σ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, isZeroSumPartition_oneBlock hn hd⟩
  rw [← partTerm_oneBlock _ hn]
  refine ⟨?_, fun h => ?_, fun hg => ?_⟩
  · rw [count_eq_sum_partTerm K hn d]
    exact Finset.single_le_sum (f := partTerm (Fintype.card K : ℤ))
      (fun τ _ => (partTerm_pos hq2 τ).le) hmem
  · by_contra hg
    obtain ⟨σ, hσ, hσne⟩ := exists_zeroSum_ne_oneBlock hn hd hg
    have hlt : ∑ τ ∈ {oneBlock hn}, partTerm (Fintype.card K : ℤ) τ <
        ∑ τ : Finpartition (Finset.univ : Finset (Fin n)) with IsZeroSumPartition d τ,
          partTerm (Fintype.card K : ℤ) τ :=
      Finset.sum_lt_sum_of_subset (i := σ) (Finset.singleton_subset_iff.mpr hmem)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩)
        (fun h => hσne (Finset.mem_singleton.mp h)) (partTerm_pos hq2 σ)
        fun τ _ _ => (partTerm_pos hq2 τ).le
    rw [← count_eq_sum_partTerm K hn d, Finset.sum_singleton] at hlt
    exact absurd h hlt.ne'
  · rw [partTerm_oneBlock]
    exact generic_diag_formula K hn d hg

end NilpotentMatricesPrescribedDiagonalCount
