/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NilpotentMatricesPrescribedDiagonalCount.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Explicit Regular Nilpotent Upper Hessenberg Witness (A2 Algebraic Witness)

Pure-kernel Lean 4 proof of `exists_regular_nilpotent_prescribed_diag`:
for every field `K`, every `n ≥ 1`, and every `d : Fin n → K` with `∑ i, d i = 0`,
there exists `A : Matrix (Fin n) (Fin n) K` with `A ^ n = 0`, `A ^ (n - 1) ≠ 0`,
and `Matrix.diag A = d`.
-/

@[expose] public section

set_option autoImplicit false

namespace NilpotentMatricesPrescribedDiagonalCount

open Polynomial

/-- Upper Hessenberg matrix with diagonal `d`, subdiagonal `1`s, and top-row entries `c j` (`j > 0`). -/
def hessenbergMat {K : Type*} [Ring K] {n : ℕ} (d c : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  fun i j =>
    if i = j then d i
    else if i.1 = j.1 + 1 then 1
    else if i.1 = 0 ∧ 0 < j.1 then c j
    else 0

lemma hessenbergMat_diag {K : Type*} [Ring K] {n : ℕ} (d c : Fin n → K) :
    Matrix.diag (hessenbergMat d c) = d := by
  ext i
  simp [Matrix.diag, hessenbergMat]

/-- Powers of `hessenbergMat d c` vanish strictly below the `k`-th subdiagonal and equal `1`
on the `k`-th subdiagonal. -/
lemma hessenbergMat_pow_subdiag {K : Type*} [Ring K] {n : ℕ} (d c : Fin n → K) :
    ∀ k : ℕ,
      (∀ i j : Fin n, j.1 + k < i.1 → (hessenbergMat d c ^ k) i j = 0) ∧
      (∀ i j : Fin n, i.1 = j.1 + k → (hessenbergMat d c ^ k) i j = 1) := by
  intro k
  induction k with
  | zero =>
    constructor
    · intro i j hij
      rw [pow_zero, Matrix.one_apply_ne (by intro h; subst h; omega)]
    · intro i j hij
      have h : i = j := Fin.ext (by omega)
      subst h
      simp
  | succ k ih =>
    rcases ih with ⟨hzero, hone⟩
    constructor
    · intro i j hij
      rw [pow_succ', Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro t _
      by_cases ht : t.1 + 1 < i.1
      · have hA : hessenbergMat d c i t = 0 := by
          unfold hessenbergMat
          split_ifs with h1 h2 h3
          · subst h1; omega
          · omega
          · omega
          · rfl
        rw [hA, zero_mul]
      · have hB : (hessenbergMat d c ^ k) t j = 0 := hzero t j (by omega)
        rw [hB, mul_zero]
    · intro i j hij
      rw [pow_succ', Matrix.mul_apply]
      have hlt : j.1 + k < n := by omega
      let t0 : Fin n := ⟨j.1 + k, hlt⟩
      rw [Finset.sum_eq_single t0]
      · have hA : hessenbergMat d c i t0 = 1 := by
          unfold hessenbergMat
          have hne : i ≠ t0 := by intro h; have := congrArg Fin.val h; simp [t0] at this; omega
          have heq : i.1 = t0.1 + 1 := by simp [t0]; omega
          simp [hne, heq]
        have hB : (hessenbergMat d c ^ k) t0 j = 1 := hone t0 j rfl
        rw [hA, hB, mul_one]
      · intro t _ hne
        by_cases h1 : j.1 + k < t.1
        · rw [hzero t j h1, mul_zero]
        · have htlt : t.1 < j.1 + k := by
            have : t.1 ≠ j.1 + k := fun h => hne (Fin.ext h)
            omega
          have hA : hessenbergMat d c i t = 0 := by
            unfold hessenbergMat
            split_ifs with h1 h2 h3
            · subst h1; omega
            · omega
            · omega
            · rfl
          rw [hA, zero_mul]
      · intro h; exact absurd (Finset.mem_univ t0) h

/-- Suffix product `p_j(X) = ∏_{i > j} (X - C (d i))`. -/
noncomputable def suffixProd {K : Type*} [CommRing K] {n : ℕ} (d : Fin n → K) (j : Fin n) :
    Polynomial K :=
  ∏ i : Fin n with j < i, (X - C (d i))

lemma suffixProd_monic {K : Type*} [CommRing K] {n : ℕ} (d : Fin n → K) (j : Fin n) :
    (suffixProd d j).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

lemma suffixProd_natDegree {K : Type*} [Field K] {n : ℕ} (d : Fin n → K) (j : Fin n) :
    (suffixProd d j).natDegree = n - 1 - j.1 := by
  unfold suffixProd
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  have hcard : (Finset.univ.filter fun i : Fin n => j < i).card = n - 1 - j.1 := by
    let e : {i : Fin n // j < i} ≃ Fin (n - 1 - j.1) :=
      { toFun := fun ⟨i, hi⟩ => ⟨i.1 - (j.1 + 1), by omega⟩
        invFun := fun k => ⟨⟨j.1 + 1 + k.1, by omega⟩, by change j.1 < j.1 + 1 + k.1; omega⟩
        left_inv := fun ⟨i, hi⟩ => Subtype.ext (Fin.ext (by change j.1 + 1 + (i.1 - (j.1 + 1)) = i.1; omega))
        right_inv := fun k => Fin.ext (by change j.1 + 1 + k.1 - (j.1 + 1) = k.1; omega) }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
  exact hcard

/-- Any polynomial of degree at most `n - 2` is a `K`-linear combination of `suffixProd d j` (`j > 0`). -/
lemma exists_coeffs_suffixProd {K : Type*} [Field K] {m : ℕ} (d : Fin (m + 2) → K) :
    ∀ k : ℕ, k ≤ m → ∀ P : Polynomial K, (P = 0 ∨ P.natDegree ≤ k) →
      ∃ c : Fin (m + 2) → K,
        (∀ j : Fin (m + 2), j.1 < m + 1 - k → c j = 0) ∧
        P = ∑ j : Fin (m + 2) with 0 < j.1, C (c j) * suffixProd d j := by
  intro k
  induction k with
  | zero =>
    intro _ P hP
    let jLast : Fin (m + 2) := ⟨m + 1, by omega⟩
    let c : Fin (m + 2) → K := fun j => if j = jLast then P.coeff 0 else 0
    refine ⟨c, ?_, ?_⟩
    · intro j hj
      have hne : j ≠ jLast := by intro h; subst h; simp [jLast] at hj
      simp [c, hne]
    · have hsum : ∑ j : Fin (m + 2) with 0 < j.1, C (c j) * suffixProd d j =
          C (P.coeff 0) * suffixProd d jLast := by
        rw [Finset.sum_eq_single jLast]
        · simp [c]
        · intro j _ hne; simp [c, hne]
        · intro h
          exfalso
          apply h
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by change 0 < m + 1; omega⟩
      rw [hsum]
      have hsuf : suffixProd d jLast = 1 := by
        unfold suffixProd
        apply Finset.prod_eq_one
        intro i hi
        rw [Finset.mem_filter] at hi
        exfalso
        have : jLast.1 < i.1 := hi.2
        simp [jLast] at this
        omega
      rw [hsuf, mul_one]
      rcases hP with rfl | hdeg
      · simp
      · exact eq_C_of_natDegree_le_zero hdeg
  | succ k ih =>
    intro hk P hP
    let jCur : Fin (m + 2) := ⟨m + 1 - (k + 1), by omega⟩
    have hjCur_pos : 0 < jCur.1 := by simp [jCur]; omega
    have hdeg_cur : (suffixProd d jCur).natDegree = k + 1 := by
      rw [suffixProd_natDegree]; simp [jCur]; omega
    let a : K := P.coeff (k + 1)
    let Q : Polynomial K := P - C a * suffixProd d jCur
    have hQ : Q = 0 ∨ Q.natDegree ≤ k := by
      by_cases hQ0 : Q = 0
      · exact Or.inl hQ0
      · right
        have hlt : Q.natDegree < k + 1 := by
          rw [natDegree_lt_iff_degree_lt hQ0]
          rw [degree_lt_iff_coeff_zero]
          intro r hr
          simp only [Q, coeff_sub, coeff_C_mul]
          by_cases heq : r = k + 1
          · subst heq
            have hlc : (suffixProd d jCur).coeff (k + 1) = 1 := by
              rw [← hdeg_cur]
              exact (suffixProd_monic d jCur).leadingCoeff
            simp [a, hlc]
          · have hgt : k + 1 < r := by omega
            have hP0 : P.coeff r = 0 := by
              rcases hP with rfl | hd
              · simp
              · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd hgt)
            have hS0 : (suffixProd d jCur).coeff r = 0 :=
              coeff_eq_zero_of_natDegree_lt (by rw [hdeg_cur]; exact hgt)
            simp [hP0, hS0]
        omega
    obtain ⟨c0, hc0_supp, hQ_eq⟩ := ih (by omega) Q hQ
    let c : Fin (m + 2) → K := fun j => if j = jCur then a else c0 j
    refine ⟨c, ?_, ?_⟩
    · intro j hj
      have hne : j ≠ jCur := by intro h; subst h; simp [jCur] at hj
      simp only [c, hne, ↓reduceIte]
      exact hc0_supp j (by omega)
    · have hc0_cur : c0 jCur = 0 := hc0_supp jCur (by simp [jCur]; omega)
      have hsum : ∑ j : Fin (m + 2) with 0 < j.1, C (c j) * suffixProd d j =
          C a * suffixProd d jCur +
            ∑ j : Fin (m + 2) with 0 < j.1, C (c0 j) * suffixProd d j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ jCur, hjCur_pos⟩)]
        have h2 : ∑ j : Fin (m + 2) with 0 < j.1, C (c0 j) * suffixProd d j =
            ∑ j ∈ (Finset.univ.filter fun j : Fin (m + 2) => 0 < j.1).erase jCur,
              C (c0 j) * suffixProd d j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ jCur, hjCur_pos⟩)]
          simp [hc0_cur]
        rw [h2]
        congr 1
        · simp [c]
        · apply Finset.sum_congr rfl
          intro j hj
          have hne : j ≠ jCur := (Finset.mem_erase.mp hj).1
          simp [c, hne]
      rw [hsum, ← hQ_eq]
      simp [Q]

/-- Characteristic polynomial of `hessenbergMat d c` for `n = m + 1`. -/
lemma hessenbergMat_charpoly {K : Type*} [Field K] {m : ℕ} (d c : Fin (m + 1) → K) :
    (hessenbergMat d c).charpoly =
      (∏ i : Fin (m + 1), (X - C (d i))) -
        ∑ j : Fin (m + 1) with 0 < j.1, C (c j) * suffixProd d j := by
  unfold Matrix.charpoly Matrix.charmatrix
  change (Matrix.scalar (Fin (m + 1)) X - (hessenbergMat d c).map C).det = _
  rw [Matrix.det_succ_row_zero]
  -- Compute each (0, j) minor by splitting Fin m at j.1 into block-lower-triangular form
  have hminor : ∀ j : Fin (m + 1),
      (Matrix.submatrix (Matrix.scalar (Fin (m + 1)) X - (hessenbergMat d c).map C)
          Fin.succ j.succAbove).det =
        (-1 : Polynomial K) ^ j.1 * suffixProd d j := by
    intro j
    let M : Matrix (Fin m) (Fin m) (Polynomial K) :=
      Matrix.submatrix (Matrix.scalar (Fin (m + 1)) X - (hessenbergMat d c).map C)
        Fin.succ j.succAbove
    -- Reindex Fin m ≃ Fin j.1 ⊕ Fin (m - j.1)
    let e : Fin j.1 ⊕ Fin (m - j.1) ≃ Fin m :=
      (finSumFinEquiv).trans (finCongr (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp j.2)))
    have hdet_eq : M.det = (Matrix.submatrix M e e).det := (Matrix.det_reindex_self e.symm M).symm
    rw [hdet_eq]
    rw [← Matrix.fromBlocks_toBlocks (Matrix.submatrix M e e)]
    have hzero12 : Matrix.toBlocks₁₂ (Matrix.submatrix M e e) = 0 := by
      ext a b
      simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.submatrix_apply, Matrix.zero_apply,
        M, Matrix.sub_apply, Matrix.scalar_apply, Matrix.map_apply]
      have ha : (e (Sum.inl a)).1 = a.1 := by simp [e]
      have hb : (e (Sum.inr b)).1 = j.1 + b.1 := by simp [e]
      have hrow : (Fin.succ (e (Sum.inl a))).1 = a.1 + 1 := by simp [ha]
      have hcol : (j.succAbove (e (Sum.inr b))).1 = j.1 + b.1 + 1 := by
        rw [Fin.succAbove_of_le_castSucc]
        · simp [hb]
        · change j.1 ≤ (e (Sum.inr b)).1; omega
      have hne : Fin.succ (e (Sum.inl a)) ≠ j.succAbove (e (Sum.inr b)) := by
        intro h; have := congrArg Fin.val h; omega
      have hH : hessenbergMat d c (Fin.succ (e (Sum.inl a))) (j.succAbove (e (Sum.inr b))) = 0 := by
        unfold hessenbergMat
        split_ifs with h1 h2 h3
        · exact absurd h1 hne
        · omega
        · omega
        · rfl
      simp [Matrix.diagonal_apply_ne _ hne, hH]
    rw [hzero12, Matrix.det_fromBlocks_zero₁₂]
    -- Top-left block is upper triangular with -1 on diagonal
    have hupper : (Matrix.toBlocks₁₁ (Matrix.submatrix M e e)).BlockTriangular id := by
      intro a b hab
      simp only [Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.submatrix_apply, M,
        Matrix.sub_apply, Matrix.scalar_apply, Matrix.map_apply]
      have ha : (e (Sum.inl a)).1 = a.1 := by simp [e]
      have hb : (e (Sum.inl b)).1 = b.1 := by simp [e]
      have hrow : (Fin.succ (e (Sum.inl a))).1 = a.1 + 1 := by simp [ha]
      have hcol : (j.succAbove (e (Sum.inl b))).1 = b.1 := by
        rw [Fin.succAbove_of_castSucc_lt]
        · simp [hb]
        · change (e (Sum.inl b)).1 < j.1; omega
      have hba : b.1 < a.1 := hab
      have hne : Fin.succ (e (Sum.inl a)) ≠ j.succAbove (e (Sum.inl b)) := by
        intro h; have := congrArg Fin.val h; omega
      have hH : hessenbergMat d c (Fin.succ (e (Sum.inl a))) (j.succAbove (e (Sum.inl b))) = 0 := by
        unfold hessenbergMat
        split_ifs with h1 h2 h3
        · exact absurd h1 hne
        · omega
        · omega
        · rfl
      simp [Matrix.diagonal_apply_ne _ hne, hH]
    have hdet11 : (Matrix.toBlocks₁₁ (Matrix.submatrix M e e)).det = (-1 : Polynomial K) ^ j.1 := by
      rw [Matrix.det_of_isUpperTriangular hupper]
      have hdiag : ∀ a : Fin j.1,
          (Matrix.toBlocks₁₁ (Matrix.submatrix M e e)) a a = -1 := by
        intro a
        simp only [Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.submatrix_apply, M,
          Matrix.sub_apply, Matrix.scalar_apply, Matrix.map_apply]
        have ha : (e (Sum.inl a)).1 = a.1 := by simp [e]
        have hrow : (Fin.succ (e (Sum.inl a))).1 = a.1 + 1 := by simp [ha]
        have hcol : (j.succAbove (e (Sum.inl a))).1 = a.1 := by
          rw [Fin.succAbove_of_castSucc_lt]
          · simp [ha]
          · change (e (Sum.inl a)).1 < j.1; omega
        have hne : Fin.succ (e (Sum.inl a)) ≠ j.succAbove (e (Sum.inl a)) := by
          intro h; have := congrArg Fin.val h; omega
        have hH : hessenbergMat d c (Fin.succ (e (Sum.inl a))) (j.succAbove (e (Sum.inl a))) = 1 := by
          unfold hessenbergMat
          simp [hne, hcol, ha]
        simp [Matrix.diagonal_apply_ne _ hne, hH]
      simp [hdiag]
    -- Bottom-right block is lower triangular with X - C (d (j + 1 + b)) on diagonal
    have hlower : (Matrix.toBlocks₂₂ (Matrix.submatrix M e e)).BlockTriangular OrderDual.toDual := by
      intro a b hab
      simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.submatrix_apply, M,
        Matrix.sub_apply, Matrix.scalar_apply, Matrix.map_apply]
      have ha : (e (Sum.inr a)).1 = j.1 + a.1 := by simp [e]
      have hb : (e (Sum.inr b)).1 = j.1 + b.1 := by simp [e]
      have hrow : (Fin.succ (e (Sum.inr a))).1 = j.1 + a.1 + 1 := by simp [ha]
      have hcol : (j.succAbove (e (Sum.inr b))).1 = j.1 + b.1 + 1 := by
        rw [Fin.succAbove_of_le_castSucc]
        · simp [hb]
        · change j.1 ≤ (e (Sum.inr b)).1; omega
      have hlt : a.1 < b.1 := hab
      have hne : Fin.succ (e (Sum.inr a)) ≠ j.succAbove (e (Sum.inr b)) := by
        intro h; have := congrArg Fin.val h; omega
      have hH : hessenbergMat d c (Fin.succ (e (Sum.inr a))) (j.succAbove (e (Sum.inr b))) = 0 := by
        unfold hessenbergMat
        split_ifs with h1 h2 h3
        · exact absurd h1 hne
        · omega
        · omega
        · rfl
      simp [Matrix.diagonal_apply_ne _ hne, hH]
    have hdet22 : (Matrix.toBlocks₂₂ (Matrix.submatrix M e e)).det = suffixProd d j := by
      rw [Matrix.det_of_isLowerTriangular _ hlower]
      have hdiag : ∀ b : Fin (m - j.1),
          (Matrix.toBlocks₂₂ (Matrix.submatrix M e e)) b b =
            X - C (d ⟨j.1 + 1 + b.1, by omega⟩) := by
        intro b
        simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.submatrix_apply, M,
          Matrix.sub_apply, Matrix.scalar_apply, Matrix.map_apply]
        have hb : (e (Sum.inr b)).1 = j.1 + b.1 := by simp [e]
        have hrow : Fin.succ (e (Sum.inr b)) = ⟨j.1 + 1 + b.1, by omega⟩ := Fin.ext (by simp [hb]; omega)
        have hcol : j.succAbove (e (Sum.inr b)) = ⟨j.1 + 1 + b.1, by omega⟩ := by
          apply Fin.ext
          rw [Fin.succAbove_of_le_castSucc]
          · simp [hb]; omega
          · change j.1 ≤ (e (Sum.inr b)).1; omega
        rw [hrow, hcol]
        simp [hessenbergMat]
      simp_rw [hdiag]
      unfold suffixProd
      refine Finset.prod_bij (fun b _ => (⟨j.1 + 1 + b.1, by omega⟩ : Fin (m + 1))) ?_ ?_ ?_ ?_
      · intro b _
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by change j.1 < j.1 + 1 + b.1; omega⟩
      · intro b1 _ b2 _ h
        have hval : j.1 + 1 + b1.1 = j.1 + 1 + b2.1 := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro i hi
        rw [Finset.mem_filter] at hi
        have hlt : j.1 < i.1 := hi.2
        refine ⟨⟨i.1 - (j.1 + 1), by omega⟩, Finset.mem_univ _, Fin.ext (by change j.1 + 1 + (i.1 - (j.1 + 1)) = i.1; omega)⟩
      · intro b _; rfl
    rw [hdet11, hdet22]
  simp_rw [hminor]
  rw [Fin.sum_univ_succ]
  have h0 : ((Matrix.scalar (Fin (m + 1)) (X : Polynomial K) - (hessenbergMat d c).map C) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial K)) 0 0 = X - C (d 0) := by
    simp [hessenbergMat]
  have hprod0 : (X - C (d 0)) * suffixProd d 0 = ∏ i : Fin (m + 1), (X - C (d i)) := by
    rw [Fin.prod_univ_succ]
    congr 1
    symm
    unfold suffixProd
    refine Finset.prod_bij (fun i _ => i.succ) ?_ ?_ ?_ ?_
    · intro i _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Fin.succ_pos i⟩
    · intro a _ b _ h; exact Fin.succ_injective _ h
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact ⟨i.pred (Fin.pos_iff_ne_zero.mp hi.2), Finset.mem_univ _, Fin.succ_pred _ _⟩
    · intro _ _; rfl
  simp only [Fin.val_zero, pow_zero, one_mul]
  rw [h0, hprod0]
  have htail : ∑ j : Fin m,
      (-1 : Polynomial K) ^ (j.succ : ℕ) *
        ((Matrix.scalar (Fin (m + 1)) (X : Polynomial K) - (hessenbergMat d c).map C) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial K)) 0 j.succ *
        ((-1 : Polynomial K) ^ (j.succ : ℕ) * suffixProd d j.succ) =
      -(∑ j : Fin (m + 1) with 0 < j.1, C (c j) * suffixProd d j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ => j.succ) ?_ ?_ ?_ ?_
    · intro j _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Fin.succ_pos j⟩
    · intro a _ b _ h; exact Fin.succ_injective _ h
    · intro j hj
      rw [Finset.mem_filter] at hj
      exact ⟨j.pred (Fin.pos_iff_ne_zero.mp hj.2), Finset.mem_univ _, Fin.succ_pred _ _⟩
    · intro j _
      have hne : (0 : Fin (m + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      have hent : ((Matrix.scalar (Fin (m + 1)) (X : Polynomial K) - (hessenbergMat d c).map C) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial K)) 0 j.succ =
          -C (c j.succ) := by
        simp [Matrix.scalar_apply, hne, hessenbergMat, Fin.succ_pos j]
      rw [hent]
      have hsq : (-1 : Polynomial K) ^ (j.succ : ℕ) * (-1 : Polynomial K) ^ (j.succ : ℕ) = 1 := by
        rw [← mul_pow]; simp
      calc (-1 : Polynomial K) ^ (j.succ : ℕ) * -C (c j.succ) *
              ((-1 : Polynomial K) ^ (j.succ : ℕ) * suffixProd d j.succ)
          = -(((-1 : Polynomial K) ^ (j.succ : ℕ) * (-1 : Polynomial K) ^ (j.succ : ℕ)) *
              (C (c j.succ) * suffixProd d j.succ)) := by ring
        _ = -(C (c j.succ) * suffixProd d j.succ) := by rw [hsq, one_mul]
  rw [htail, sub_eq_add_neg]

/-- **(A2, algebraic witness)** Explicit regular nilpotent matrix with prescribed trace-zero
diagonal over any field `K` (in every characteristic), for `n ≥ 1`. -/
theorem exists_regular_nilpotent_prescribed_diag {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (d : Fin n → K) (hd : (∑ i : Fin n, d i) = 0) :
    ∃ A : Matrix (Fin n) (Fin n) K,
      A ^ n = 0 ∧ A ^ (n - 1) ≠ 0 ∧ Matrix.diag A = d := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      refine ⟨0, by simp, ?_, ?_⟩
      · intro h
        have h00 : ((0 : Matrix (Fin 1) (Fin 1) K) ^ 0) 0 0 = 0 := by
          rw [show (0 : Matrix (Fin 1) (Fin 1) K) ^ 0 = 0 from h]; rfl
        simp at h00
      · ext i
        have hi : i = 0 := Fin.ext (by omega)
        subst hi
        simpa [Matrix.diag] using hd.symm
    | succ m =>
      -- n = m + 2 ≥ 2
      let P : Polynomial K := (∏ i : Fin (m + 2), (X - C (d i))) - X ^ (m + 2)
      -- Show P = 0 or P.natDegree ≤ m
      have hP : P = 0 ∨ P.natDegree ≤ m := by
        by_cases hP0 : P = 0
        · exact Or.inl hP0
        · right
          have hlt : P.natDegree < m + 1 := by
            rw [natDegree_lt_iff_degree_lt hP0, degree_lt_iff_coeff_zero]
            intro r hr
            simp only [P, coeff_sub]
            have hprod_monic : (∏ i : Fin (m + 2), (X - C (d i))).Monic :=
              monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
            have hprod_deg : (∏ i : Fin (m + 2), (X - C (d i))).natDegree = m + 2 := by
              rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
              simp
            by_cases hr1 : r = m + 1
            · subst hr1
              have hcoeff_sub : ∀ (s : Finset (Fin (m + 2))), s.Nonempty →
                  (∏ i ∈ s, (X - C (d i))).coeff (s.card - 1) = -(∑ i ∈ s, d i) := by
                intro s
                induction s using Finset.induction_on with
                | empty => intro h; exact absurd h Finset.not_nonempty_empty
                | @insert a s ha ih =>
                  intro _
                  have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
                  rw [Finset.prod_insert ha, hcard, Nat.add_sub_cancel, Finset.sum_insert ha]
                  rw [sub_mul, coeff_sub, coeff_C_mul]
                  have hmon_s : (∏ i ∈ s, (X - C (d i))).Monic :=
                    monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
                  have hdeg_s : (∏ i ∈ s, (X - C (d i))).natDegree = s.card := by
                    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
                    simp
                  have hlc_s : (∏ i ∈ s, (X - C (d i))).coeff s.card = 1 := by
                    rw [← hdeg_s]; exact hmon_s.leadingCoeff
                  rw [hlc_s, mul_one]
                  rcases s.eq_empty_or_nonempty with rfl | hsne
                  · simp
                  · have hpos : 0 < s.card := hsne.card_pos
                    have hprev := ih hsne
                    have hsucc : s.card = (s.card - 1) + 1 := (Nat.sub_add_cancel hpos).symm
                    have hxm : (X * ∏ i ∈ s, (X - C (d i))).coeff s.card =
                        (∏ i ∈ s, (X - C (d i))).coeff (s.card - 1) := by
                      conv_lhs => rw [hsucc]
                      rw [coeff_X_mul]
                    rw [hxm, hprev]
                    ring
              have h1 : (∏ i : Fin (m + 2), (X - C (d i))).coeff (m + 1) = -(∑ i : Fin (m + 2), d i) := by
                have h := hcoeff_sub Finset.univ Finset.univ_nonempty
                simp only [Finset.card_univ, Fintype.card_fin] at h
                exact h
              simp [h1, hd, coeff_X_pow]
            · by_cases hr2 : r = m + 2
              · subst hr2
                have hlc : (∏ i : Fin (m + 2), (X - C (d i))).coeff (m + 2) = 1 := by
                  simpa only [Polynomial.leadingCoeff, hprod_deg] using hprod_monic.leadingCoeff
                simp [hlc]
              · have hgt : m + 2 < r := by omega
                have hne : r ≠ m + 2 := by omega
                rw [coeff_eq_zero_of_natDegree_lt (by rw [hprod_deg]; exact hgt)]
                simp [coeff_X_pow, hne]
          omega
      obtain ⟨c, _, hcP⟩ := exists_coeffs_suffixProd d m le_rfl P hP
      refine ⟨hessenbergMat d c, ?_, ?_, hessenbergMat_diag d c⟩
      · have hcp : (hessenbergMat d c).charpoly = X ^ (m + 2) := by
          rw [hessenbergMat_charpoly, ← hcP]
          simp [P]
        have haeval := Matrix.aeval_self_charpoly (hessenbergMat d c)
        rw [hcp, map_pow, aeval_X] at haeval
        exact haeval
      · intro h0
        have hent := (hessenbergMat_pow_subdiag d c (m + 1)).2 ⟨m + 1, by omega⟩ ⟨0, by omega⟩
          (by simp)
        have hzero : (hessenbergMat d c ^ (m + 1)) ⟨m + 1, by omega⟩ ⟨0, by omega⟩ = 0 := by
          rw [show hessenbergMat d c ^ (m + 1) = 0 from h0]; rfl
        rw [hent] at hzero
        exact one_ne_zero hzero

end NilpotentMatricesPrescribedDiagonalCount
