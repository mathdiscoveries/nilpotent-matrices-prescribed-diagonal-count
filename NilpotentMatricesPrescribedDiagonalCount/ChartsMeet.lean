/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# A nilpotent matrix with prescribed diagonal seen by all but one basis vector

For `n ≥ 3`, a diagonal `d` with sum zero and an index `m` there is a matrix `A` with diagonal `d`,
`A ^ n = 0`, and `A ^ (n - 1) e_i ≠ 0` for every `i ≠ m`. For `m` the second index it is a
conjugate `T⁻¹ N T` of the shift matrix `N` by a unitriangular matrix `T`, and the other `m` follow
by swapping two indices; the diagonal depends only on the first superdiagonal of `T`, and the
vectors `e_i` that `A ^ (n - 1)` does not kill are read off from the first row of `T`.
-/

@[expose] public section

set_option autoImplicit false

namespace NilpotentMatricesPrescribedDiagonalCount

variable {K : Type*} [Field K] {n : ℕ}

/-- The shift matrix, with entries `1` just below the diagonal. -/
def shiftMatrix (K : Type*) [Field K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun a b => if (a : ℕ) = b + 1 then 1 else 0

theorem shiftMatrix_pow_apply (s : ℕ) (a b : Fin n) :
    (shiftMatrix K n ^ s) a b = if (a : ℕ) = b + s then 1 else 0 := by
  induction s generalizing b with
  | zero => simp [Matrix.one_apply, Fin.ext_iff]
  | succ s ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases hb : (b : ℕ) + 1 < n
    · rw [Finset.sum_eq_single ⟨b + 1, hb⟩]
      · rw [ih]
        simp only [shiftMatrix, Matrix.of_apply, ite_true, mul_one]
        congr 1
        rw [show (b : ℕ) + 1 + s = b + (s + 1) by ring]
      · intro c _ hc
        have : ¬ (c : ℕ) = b + 1 := fun h => hc (Fin.ext h)
        simp [shiftMatrix, this]
      · simp
    · rw [ite_eq_right (by have := a.2; omega)]
      refine Finset.sum_eq_zero fun c _ => ?_
      have : ¬ (c : ℕ) = b + 1 := by have := c.2; omega
      simp [shiftMatrix, this]

/-- The unitriangular matrix used for the conjugation: ones on the diagonal and in the first row
from the third column on, and minus the partial sums of `d` just above the diagonal. -/
def conjMatrix (d : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun a b =>
    if a = b then 1
    else if (b : ℕ) = a + 1 then -∑ c ∈ Finset.univ.filter (fun c : Fin n => c ≤ a), d c
    else if (a : ℕ) = 0 then 1
    else 0

/-- The case where the exceptional index is the second one. -/
theorem exists_nilpotent_seen_by_all_but_second (hn : 3 ≤ n) (d : Fin n → K)
    (hd : ∑ i, d i = 0) :
    ∃ A : Matrix (Fin n) (Fin n) K, Matrix.diag A = d ∧ A ^ n = 0 ∧
      ∀ i : Fin n, (i : ℕ) ≠ 1 → ∃ j, (A ^ (n - 1)) j i ≠ 0 := by
  set T := conjMatrix d with hT
  have hTdiag : ∀ a, T a a = 1 := fun a => by simp [hT, conjMatrix]
  have hTlow : ∀ a b : Fin n, b < a → T a b = 0 := by
    intro a b hab
    have h1 : a ≠ b := hab.ne'
    have h2 : (b : ℕ) < a := hab
    have h3 : ¬ (b : ℕ) = a + 1 := by omega
    have h4 : ¬ (a : ℕ) = 0 := by omega
    simp [hT, conjMatrix, h1, h3, h4]
  have htri : T.BlockTriangular id := fun a b hab => hTlow a b hab
  have hdet : T.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_eq_one fun a _ => hTdiag a
  have hunit : IsUnit T.det := by rw [hdet]; exact isUnit_one
  let : Invertible T := Matrix.invertibleOfIsUnitDet T hunit
  set U := T⁻¹ with hU
  have hUT : U * T = 1 := Matrix.nonsing_inv_mul T hunit
  have hTU : T * U = 1 := Matrix.mul_nonsing_inv T hunit
  have hUlow : ∀ a b : Fin n, b < a → U a b = 0 := by
    intro a b hab
    exact (Matrix.blockTriangular_inv_of_blockTriangular htri) hab
  have hUdiag : ∀ a, U a a = 1 := by
    intro a
    have := congrFun (congrFun hUT a) a
    rw [Matrix.mul_apply, Finset.sum_eq_single a, hTdiag, mul_one, Matrix.one_apply_eq] at this
    · exact this
    · intro c _ hc
      rcases lt_or_gt_of_ne hc with h | h
      · rw [hUlow a c h, zero_mul]
      · rw [hTlow c a h, mul_zero]
    · simp
  have hUsup : ∀ a b : Fin n, (b : ℕ) = a + 1 → U a b = -T a b := by
    intro a b hab
    have hne : a ≠ b := fun h => by rw [h] at hab; omega
    have := congrFun (congrFun hUT a) b
    rw [Matrix.mul_apply, Matrix.one_apply_ne hne, Finset.sum_eq_add a b hne, hUdiag, one_mul,
      hTdiag, mul_one] at this
    · exact eq_neg_of_add_eq_zero_right this
    · rintro c _ ⟨h1, h2⟩
      have h1' : (c : ℕ) ≠ a := fun h => h1 (Fin.ext h)
      have h2' : (c : ℕ) ≠ b := fun h => h2 (Fin.ext h)
      by_cases h : c < a
      · rw [hUlow a c h, zero_mul]
      · have h3 : ¬ (c : ℕ) < a := h
        rw [hTlow c b (show (b : ℕ) < c by omega), mul_zero]
    · simp
    · simp
  have hTsup : ∀ a b : Fin n, (b : ℕ) = a + 1 →
      T a b = -∑ c ∈ Finset.univ.filter (fun c : Fin n => c ≤ a), d c := by
    intro a b hab
    have hne : a ≠ b := fun h => by rw [h] at hab; omega
    simp [hT, conjMatrix, hne, hab]
  have hpow : ∀ s, (U * shiftMatrix K n * T) ^ s = U * shiftMatrix K n ^ s * T := by
    intro s
    induction s with
    | zero => simp [hUT]
    | succ s ih =>
      rw [pow_succ, ih, pow_succ]
      calc _ = U * shiftMatrix K n ^ s * (T * U) * shiftMatrix K n * T := by
            simp only [mul_assoc]
        _ = _ := by rw [hTU]; simp only [mul_assoc, one_mul]
  refine ⟨U * shiftMatrix K n * T, ?_, ?_, ?_⟩
  · funext a
    -- `(U N T) a a = ∑ l, U a (l + 1) * T l a`
    have hNT : ∀ c b, (shiftMatrix K n * T) c b =
        if h : 0 < (c : ℕ) then T ⟨c - 1, by omega⟩ b else 0 := by
      intro c b
      rw [Matrix.mul_apply]
      split_ifs with h
      · rw [Finset.sum_eq_single ⟨c - 1, by omega⟩]
        · have : (c : ℕ) = c - 1 + 1 := by omega
          simp [shiftMatrix, ← this]
        · intro l _ hl
          have : ¬ (c : ℕ) = l + 1 := fun h' => hl (Fin.ext (by simp only; omega))
          simp [shiftMatrix, this]
        · simp
      · refine Finset.sum_eq_zero fun l _ => ?_
        have : ¬ (c : ℕ) = l + 1 := by omega
        simp [shiftMatrix, this]
    have hentry : (U * shiftMatrix K n * T) a a =
        (if h : 0 < (a : ℕ) then T ⟨a - 1, by omega⟩ a else 0) +
          (if h : (a : ℕ) + 1 < n then U a ⟨a + 1, h⟩ else 0) := by
      rw [mul_assoc, Matrix.mul_apply]
      by_cases ha : (a : ℕ) + 1 < n
      · have hne : a ≠ ⟨a + 1, ha⟩ := fun h => by
          have := congrArg Fin.val h; simp only at this; omega
        rw [Finset.sum_eq_add a ⟨a + 1, ha⟩ hne, dite_eq_left ha, hUdiag, one_mul, hNT, hNT,
          dite_eq_left (show 0 < (a : ℕ) + 1 by omega)]
        · have : (⟨(a : ℕ) + 1 - 1, by omega⟩ : Fin n) = a := Fin.ext (by simp)
          rw [this, hTdiag, mul_one]
        · rintro c _ ⟨h1, h2⟩
          have h1' : (c : ℕ) ≠ a := fun h => h1 (Fin.ext h)
          have h2' : (c : ℕ) ≠ a + 1 := fun h => h2 (Fin.ext h)
          by_cases h : c < a
          · rw [hUlow a c h, zero_mul]
          · have h3 : ¬ (c : ℕ) < a := h
            rw [hNT, dite_eq_left (by omega),
              hTlow _ a (show (a : ℕ) < c - 1 by omega), mul_zero]
        · simp
        · simp
      · rw [Finset.sum_eq_single a, dite_eq_right ha, add_zero, hUdiag, one_mul, hNT]
        · intro c _ hc
          have h1' : (c : ℕ) ≠ a := fun h => hc (Fin.ext h)
          rw [hUlow a c (show (c : ℕ) < a by omega), zero_mul]
        · simp
    rw [Matrix.diag_apply, hentry]
    have hstep : ∀ (e : Fin n), (a : ℕ) = e + 1 →
        ∑ c ∈ Finset.univ.filter (fun c : Fin n => c ≤ a), d c =
          d a + ∑ c ∈ Finset.univ.filter (fun c : Fin n => c ≤ e), d c := by
      intro e he
      have : Finset.univ.filter (fun c : Fin n => c ≤ a) =
          insert a (Finset.univ.filter (fun c : Fin n => c ≤ e)) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
          Fin.ext_iff]
        omega
      rw [this, Finset.sum_insert]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
      omega
    have h1 : (if h : (a : ℕ) + 1 < n then U a ⟨a + 1, h⟩ else 0) =
        ∑ c ∈ Finset.univ.filter (fun c : Fin n => c ≤ a), d c := by
      split_ifs with h
      · rw [hUsup _ _ rfl, hTsup _ _ rfl, neg_neg]
      · rw [← hd]
        refine (Finset.sum_congr ?_ fun _ _ => rfl).symm
        ext c
        have h2 := c.2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, iff_true]
        omega
    rw [h1]
    split_ifs with h
    · rw [hTsup ⟨a - 1, by omega⟩ a (by simp only; omega),
        hstep ⟨a - 1, by omega⟩ (by simp only; omega)]
      ring
    · rw [zero_add, Finset.sum_eq_single a]
      · intro c hc hca
        have h2 : (c : ℕ) ≤ a := (Finset.mem_filter.mp hc).2
        exact absurd (Fin.ext (by omega)) hca
      · simp
  · rw [hpow]
    have : shiftMatrix K n ^ n = 0 := by
      ext a b
      rw [shiftMatrix_pow_apply, ite_eq_right (by have := a.2; omega)]; rfl
    rw [this]; simp
  · intro i hi
    refine ⟨⟨n - 1, by omega⟩, ?_⟩
    rw [hpow, mul_assoc, Matrix.mul_apply, Finset.sum_eq_single ⟨n - 1, by omega⟩, hUdiag, one_mul,
      Matrix.mul_apply, Finset.sum_eq_single ⟨0, by omega⟩, shiftMatrix_pow_apply]
    · by_cases h0 : (⟨0, by omega⟩ : Fin n) = i
      · simp [hT, conjMatrix, h0]
      · simp [hT, conjMatrix, h0, hi]
    · intro c _ hc
      have : ¬ (c : ℕ) = 0 := fun h => hc (Fin.ext h)
      rw [shiftMatrix_pow_apply, ite_eq_right (by simp only; omega), zero_mul]
    · simp
    · intro c _ hc
      have : ¬ (c : ℕ) = n - 1 := fun h => hc (Fin.ext h)
      rw [hUlow _ c (show (c : ℕ) < n - 1 by have := c.2; omega), zero_mul]
    · simp

/-- **A common point of the charts.** -/
theorem exists_nilpotent_seen_by_all_but (hn : 3 ≤ n) (d : Fin n → K) (hd : ∑ i, d i = 0)
    (m : Fin n) :
    ∃ A : Matrix (Fin n) (Fin n) K, Matrix.diag A = d ∧ A ^ n = 0 ∧
      ∀ i, i ≠ m → ∃ j, (A ^ (n - 1)) j i ≠ 0 := by
  let σ : Equiv.Perm (Fin n) := Equiv.swap m ⟨1, by omega⟩
  obtain ⟨A, h1, h2, h3⟩ := exists_nilpotent_seen_by_all_but_second hn (d ∘ σ)
    (by rw [← hd]; exact Equiv.sum_comp σ d)
  have hpow : ∀ s, (A.submatrix σ σ) ^ s = (A ^ s).submatrix σ σ := by
    intro s
    induction s with
    | zero => rw [pow_zero, pow_zero, Matrix.submatrix_one_equiv]
    | succ s ih => rw [pow_succ, ih, pow_succ, Matrix.submatrix_mul_equiv]
  refine ⟨A.submatrix σ σ, ?_, by rw [hpow, h2]; rfl, fun i hi => ?_⟩
  · funext i
    have := congrFun h1 (σ i)
    rw [Matrix.diag_apply] at this ⊢
    rw [Matrix.submatrix_apply, this, Function.comp_apply, Equiv.swap_apply_self]
  · have hσ : (σ i : ℕ) ≠ 1 := by
      intro h
      apply hi
      have : σ i = ⟨1, by omega⟩ := Fin.ext h
      rw [← Equiv.swap_apply_right m (⟨1, by omega⟩ : Fin n)] at this
      have h4 := congrArg σ this
      simpa [σ] using h4
    obtain ⟨j, hj⟩ := h3 (σ i) hσ
    refine ⟨σ j, ?_⟩
    rw [hpow, Matrix.submatrix_apply, Equiv.swap_apply_self]
    exact hj

end NilpotentMatricesPrescribedDiagonalCount
