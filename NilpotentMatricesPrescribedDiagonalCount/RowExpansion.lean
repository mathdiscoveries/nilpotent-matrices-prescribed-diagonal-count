/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Expanding the characteristic polynomial along a row

For a fixed row `i`, the coefficients of `X ^ k`, `k < n - 1`, in the characteristic polynomial of
`A` are affine-linear in the off-diagonal entries of that row. Their linear part is the negative of
the cofactor matrix, a square matrix that does not depend on row `i`. For a nilpotent matrix over a
field the entries of the cofactor matrix are entries of the powers of `A`. Its determinant is
nonzero if `A ^ (n - 1)` does not kill the `i`-th basis vector. The converse is proved for `n ≥ 2`.
-/

@[expose] public section

set_option autoImplicit false

namespace NilpotentMatricesPrescribedDiagonalCount

open Polynomial

section Ring

variable {R T : Type*} [CommRing R] [CommRing T] {n : ℕ}

/-- The cofactor of the entry `(i, j)` of `X - A`. -/
noncomputable def rowCofactor (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) : R[X] :=
  A.charmatrix.adjugate j i

/-- A numbering of the `n - 1` indices other than `i`. -/
noncomputable def rowEquiv (i : Fin n) : Fin (n - 1) ≃ {j : Fin n // j ≠ i} :=
  Fintype.equivOfCardEq (by simp)

/-- The matrix of the linear forms in row `i` that are subtracted from `rowConst` to give the
coefficients of `X ^ k`, `k < n - 1`, of the characteristic polynomial. -/
noncomputable def cofactorMatrix (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    Matrix {j : Fin n // j ≠ i} {j : Fin n // j ≠ i} R :=
  Matrix.of fun a j => (rowCofactor A i j).coeff ((rowEquiv i).symm a)

/-- The part of the coefficients that does not involve the off-diagonal entries of row `i`. -/
noncomputable def rowConst (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    {j : Fin n // j ≠ i} → R :=
  fun a => ((X - C (A i i)) * rowCofactor A i i).coeff ((rowEquiv i).symm a)

/-- The coefficients of the characteristic polynomial are affine-linear in row `i`. -/
theorem charpoly_coeff_row (A : Matrix (Fin n) (Fin n) R) (i : Fin n) (a : {j : Fin n // j ≠ i}) :
    A.charpoly.coeff ((rowEquiv i).symm a) =
      rowConst A i a - (cofactorMatrix A i).mulVec (fun j => A i j) a := by
  rw [Matrix.charpoly, Matrix.det_eq_sum_mul_adjugate_row _ i,
    Fintype.sum_eq_add_sum_subtype_ne _ i, coeff_add, finsetSum_coeff, sub_eq_add_neg]
  congr 1
  · rw [rowConst, rowCofactor, Matrix.charmatrix_apply_eq]
  · rw [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.charmatrix_apply_ne _ _ _ j.2.symm, neg_mul, coeff_neg, coeff_C_mul, mul_comm]
    rfl

/-- The cofactors of row `i` do not depend on row `i`. -/
theorem rowCofactor_congr {A B : Matrix (Fin n) (Fin n) R} {i : Fin n}
    (h : ∀ a, a ≠ i → ∀ b, A a b = B a b) (j : Fin n) :
    rowCofactor A i j = rowCofactor B i j := by
  rw [rowCofactor, rowCofactor, Matrix.adjugate_apply, Matrix.adjugate_apply]
  congr 1
  ext1 a b
  by_cases ha : a = i
  · subst ha; simp
  · rw [Matrix.updateRow_ne ha, Matrix.updateRow_ne ha, Matrix.charmatrix_apply,
      Matrix.charmatrix_apply, h a ha b]

theorem cofactorMatrix_congr {A B : Matrix (Fin n) (Fin n) R} {i : Fin n}
    (h : ∀ a, a ≠ i → ∀ b, A a b = B a b) : cofactorMatrix A i = cofactorMatrix B i := by
  ext a j
  simp only [cofactorMatrix, Matrix.of_apply, rowCofactor_congr h]

theorem rowConst_congr {A B : Matrix (Fin n) (Fin n) R} {i : Fin n}
    (h : ∀ a, a ≠ i → ∀ b, A a b = B a b) (hi : A i i = B i i) :
    rowConst A i = rowConst B i := by
  funext a
  rw [rowConst, rowConst, rowCofactor_congr h, hi]

theorem rowCofactor_map (f : R →+* T) (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    rowCofactor (A.map f) i j = (rowCofactor A i j).map f := by
  have h := RingHom.map_adjugate (Polynomial.mapRingHom f) A.charmatrix
  rw [rowCofactor, rowCofactor, Matrix.charmatrix_map]
  exact (congrFun (congrFun h j) i).symm

theorem cofactorMatrix_map (f : R →+* T) (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    cofactorMatrix (A.map f) i = (cofactorMatrix A i).map f := by
  ext a j
  simp only [cofactorMatrix, Matrix.of_apply, Matrix.map_apply, rowCofactor_map, coeff_map]

theorem rowConst_map (f : R →+* T) (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    rowConst (A.map f) i = f ∘ rowConst A i := by
  funext a
  rw [Function.comp_apply, rowConst, rowConst, rowCofactor_map, ← coeff_map]
  simp

end Ring

section Field

variable {K : Type*} [Field K] {n : ℕ}

/-- For a nilpotent matrix the cofactors of `X - A` have the entries of the powers of `A` as
coefficients. -/
theorem rowCofactor_coeff_of_nilpotent (A : Matrix (Fin n) (Fin n) K) (hA : A ^ n = 0)
    (hχ : A.charpoly = X ^ n) (i j : Fin n) {k : ℕ} (hk : k < n) :
    (rowCofactor A i j).coeff k = (A ^ (n - 1 - k)) j i := by
  set B : Matrix (Fin n) (Fin n) K[X] := A.map C with hB
  set x : Matrix (Fin n) (Fin n) K[X] := Matrix.scalar (Fin n) X with hx
  have hcomm : Commute x B := Matrix.scalar_commute _ (fun r => Commute.all _ _) _
  have hgeom := hcomm.mul_geom_sum₂ n
  have hBn : ∀ m, B ^ m = (A ^ m).map C := fun m =>
    (map_pow (C.mapMatrix : Matrix (Fin n) (Fin n) K →+* _) A m).symm
  have hB0 : B ^ n = 0 := by rw [hBn, hA]; simp
  set Q := ∑ m ∈ Finset.range n, x ^ m * B ^ (n - 1 - m) with hQ
  have hcm : A.charmatrix = x - B := rfl
  have h1 : (X ^ n : K[X]) • Q = (X ^ n : K[X]) • A.charmatrix.adjugate := by
    have h2 : A.charmatrix.adjugate * ((x - B) * Q) = A.charmatrix.adjugate * x ^ n := by
      rw [hgeom, hB0, sub_zero]
    rw [← mul_assoc, ← hcm, Matrix.adjugate_mul] at h2
    have h3 : A.charmatrix.det = X ^ n := hχ
    have h4 : x ^ n = (X ^ n : K[X]) • (1 : Matrix (Fin n) (Fin n) K[X]) := by
      rw [hx, ← map_pow, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
    rw [h3, h4, smul_mul_assoc, one_mul, mul_smul_comm, mul_one] at h2
    exact h2
  have h5 : Q j i = rowCofactor A i j := by
    have := congrFun (congrFun h1 j) i
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul] at this
    exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) this
  rw [← h5, hQ, Matrix.sum_apply, finsetSum_coeff, Finset.sum_eq_single k]
  · rw [hBn, hx, ← map_pow, Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.map_apply,
      coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_C_zero]
  · intro m _ hm
    rw [hBn, hx, ← map_pow, Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.map_apply,
      coeff_X_pow_mul', coeff_C]
    split_ifs
    · omega
    · rfl
    · rfl
  · intro h
    exact absurd (Finset.mem_range.mpr hk) h

/-- For a nilpotent matrix `A`, if `A ^ (n - 1)` does not kill the `i`-th basis vector, the cofactor
matrix of row `i` is invertible. -/
theorem cofactorMatrix_det_ne_zero (A : Matrix (Fin n) (Fin n) K) (hA : A ^ n = 0)
    (hχ : A.charpoly = X ^ n) (i j : Fin n) (h : (A ^ (n - 1)) j i ≠ 0) :
    (cofactorMatrix A i).det ≠ 0 := by
  have hn : 0 < n := i.pos
  rw [← Matrix.det_transpose]
  intro hdet
  obtain ⟨c, hc, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  -- the corresponding combination of the vectors `A ^ m e_i`
  let c' : Fin n → K := fun m => if hm : (m : ℕ) < n - 1 then c (rowEquiv i ⟨m, hm⟩) else 0
  have hsum : ∀ l, l ≠ i → ∑ m : Fin n, c' m * (A ^ (n - 1 - m)) l i = 0 := by
    intro l hl
    have h1 := congrFun hc0 ⟨l, hl⟩
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1
    rw [← Equiv.sum_comp (rowEquiv i)] at h1
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Fin.sum_univ_castSucc]
    have h2 : c' (Fin.last n') = 0 := dite_eq_right (by simp)
    rw [h2, zero_mul, add_zero]
    refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) h1
    have hm : (m : ℕ) < n' + 1 - 1 := m.2
    rw [Matrix.transpose_apply, cofactorMatrix, Matrix.of_apply, Equiv.symm_apply_apply,
      rowCofactor_coeff_of_nilpotent A hA hχ i l (by omega), mul_comm]
    simp only [c', Fin.val_castSucc]
    rw [dite_eq_left hm]
    rfl
  set μ : K := ∑ m : Fin n, c' m * (A ^ (n - 1 - m)) i i with hμ
  -- in terms of matrices acting on `e_i`
  have hvec : ∀ l, ∑ m : Fin n, c' m * (A ^ (n - 1 - m)) l i = μ * (1 : Matrix _ _ K) l i := by
    intro l
    by_cases hl : l = i
    · rw [hl, Matrix.one_apply_eq, mul_one]
    · rw [hsum l hl, Matrix.one_apply_ne hl, mul_zero]
  have hmul : ∀ (s : ℕ) l, ∑ m : Fin n, c' m * (A ^ (s + (n - 1 - m))) l i = μ * (A ^ s) l i := by
    intro s l
    calc _ = ∑ m : Fin n, ∑ t, (A ^ s) l t * (c' m * (A ^ (n - 1 - m)) t i) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [pow_add, Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => by ring
      _ = ∑ t, (A ^ s) l t * (μ * (1 : Matrix _ _ K) t i) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t _ => by rw [← hvec, Finset.mul_sum]
      _ = _ := by
          rw [Finset.sum_eq_single i] <;> simp +contextual [mul_comm, Matrix.one_apply]
  have hAz : ∀ s, n ≤ s → A ^ s = 0 := fun s hs => pow_eq_zero_of_le hs hA
  have hc'last : ∀ m : Fin n, ¬ (m : ℕ) < n - 1 → c' m = 0 := fun m hm => dite_eq_right hm
  have hμ0 : μ = 0 := by
    have h1 := hmul (n - 1) j
    rw [Finset.sum_eq_zero] at h1
    · exact (mul_eq_zero.mp h1.symm).resolve_right h
    · intro m _
      by_cases hm : (m : ℕ) < n - 1
      · rw [hAz _ (by omega)]; simp
      · rw [hc'last m hm, zero_mul]
  have hall : ∀ (t : ℕ) (m : Fin n), n - 1 - (m : ℕ) ≤ t → c' m = 0 := by
    intro t
    induction t with
    | zero => exact fun m hm => hc'last m (by omega)
    | succ t ih =>
      intro m hm
      by_cases hm' : n - 1 - (m : ℕ) ≤ t
      · exact ih m hm'
      have h1 := hmul m j
      rw [hμ0, zero_mul, Finset.sum_eq_single m] at h1
      · have : (m : ℕ) + (n - 1 - m) = n - 1 := by omega
        rw [this] at h1
        exact (mul_eq_zero.mp h1).resolve_right h
      · intro m' _ hne
        by_cases h2 : n - 1 - (m' : ℕ) ≤ t
        · rw [ih m' h2, zero_mul]
        · have : (m' : ℕ) ≠ m := fun h => hne (Fin.ext h)
          rw [hAz _ (by omega)]; simp
      · simp
  apply hc
  funext a
  have h1 := hall n ⟨(rowEquiv i).symm a, by omega⟩ (by omega)
  simpa [c'] using h1

/-- For a nilpotent matrix `A` and `n ≥ 2`, if the cofactor matrix of row `i` is invertible, then
`A ^ (n - 1)` does not kill the `i`-th basis vector. -/
theorem exists_pow_ne_zero_of_cofactorMatrix_det (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) K)
    (hA : A ^ n = 0) (hχ : A.charpoly = X ^ n) (i : Fin n) (h : (cofactorMatrix A i).det ≠ 0) :
    ∃ j, (A ^ (n - 1)) j i ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply h
  apply Matrix.det_eq_zero_of_row_eq_zero (rowEquiv i ⟨0, by omega⟩)
  intro j
  rw [cofactorMatrix, Matrix.of_apply, Equiv.symm_apply_apply,
    rowCofactor_coeff_of_nilpotent A hA hχ i j (by simp only; omega)]
  exact hcon j

end Field

end NilpotentMatricesPrescribedDiagonalCount
