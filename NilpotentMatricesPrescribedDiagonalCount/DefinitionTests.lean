/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NilpotentMatricesPrescribedDiagonalCount
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases

/-!
# Tests of nine definitions used in the proofs about the scheme `𝒩_d`

These nine definitions do not occur in `Challenge.lean`. Each one has a test that holds and one that
fails. The definitions of `Challenge.lean` are tested in `Sanity.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace NilpotentMatricesPrescribedDiagonalCount.DefinitionTests

open NilpotentMatricesPrescribedDiagonalCount

/-- Affirmative: the shift matrix has the entry `1` just below the diagonal. -/
theorem shiftMatrix_yes : shiftMatrix (ZMod 3) 2 1 0 = 1 := by simp [shiftMatrix]

/-- Negative: the shift matrix does not have the entry `1` above the diagonal. -/
theorem shiftMatrix_no : shiftMatrix (ZMod 3) 2 0 1 ≠ 1 := by simp [shiftMatrix]

/-- Affirmative: the entry above the diagonal is minus the partial sum of the diagonal. -/
theorem conjMatrix_yes : conjMatrix (![(1 : ZMod 3), 2]) 0 1 = 2 := by decide

/-- Negative: the entry in the last row and first column is not `1`. -/
theorem conjMatrix_no : conjMatrix (![(1 : ZMod 3), 2]) 1 0 ≠ 1 := by decide

/-- Affirmative: every matrix commutes with itself. -/
theorem matCommutant_yes (A : Matrix (Fin 2) (Fin 2) (ZMod 3)) : A ∈ matCommutant A := rfl

/-- Negative: two matrix units that do not commute. -/
theorem matCommutant_no :
    (!![(1 : ZMod 3), 0; 0, 0]) ∉ matCommutant (!![(0 : ZMod 3), 1; 0, 0]) := by
  intro h
  have h1 : (!![(0 : ZMod 3), 1; 0, 0]) * !![(1 : ZMod 3), 0; 0, 0] =
    !![(1 : ZMod 3), 0; 0, 0] * !![(0 : ZMod 3), 1; 0, 0] := h
  have h2 := congrFun (congrFun h1 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h2

/-- Affirmative: the off-diagonal entries are the given ones. -/
theorem offDiagMatrix_yes : offDiagMatrix (fun _ => (1 : ZMod 3)) (0 : Fin 2) 1 = 1 := by
  simp [offDiagMatrix]

/-- Negative: the diagonal entries are not the given ones. -/
theorem offDiagMatrix_no : offDiagMatrix (fun _ => (1 : ZMod 3)) (0 : Fin 2) 0 ≠ 1 := by
  simp [offDiagMatrix]

/-- Affirmative: a matrix unit is orthogonal to its commutant. -/
theorem commutantPerp_yes :
    (fun p => if p.1 = (0, 1) then 1 else 0) ∈ commutantPerp (!![(0 : ZMod 3), 1; 0, 0]) := by
  intro Y hY
  have h1 : (!![(0 : ZMod 3), 1; 0, 0]) * Y = Y * !![(0 : ZMod 3), 1; 0, 0] := hY
  have h2 : Y 1 0 = 0 := by
    have := congrFun (congrFun h1 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, offDiagMatrix, h2]

/-- Negative: the transposed matrix unit is not orthogonal to this commutant. -/
theorem commutantPerp_no :
    (fun p => if p.1 = (1, 0) then 1 else 0) ∉ commutantPerp (!![(0 : ZMod 3), 1; 0, 0]) := by
  intro h
  have h1 := h _ (matCommutant_yes _)
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, offDiagMatrix] at h1

/-- Affirmative: the translation by `1` maps `X` to `X + 1`. -/
theorem translate_yes :
    translate (fun _ : Fin 1 => (1 : ZMod 3)) (MvPolynomial.X 0) = MvPolynomial.X 0 + 1 := by
  simp [translate]

/-- Negative: the translation by `1` is not the identity. -/
theorem translate_no :
    translate (fun _ : Fin 1 => (1 : ZMod 3)) (MvPolynomial.X 0) ≠ MvPolynomial.X 0 := by
  simp [translate]

/-- For `n = 2` the chart of row `0` is given by the variable `x₁₀`. -/
theorem cofactorDet_yes (d : Fin 2 → ZMod 3) : cofactorDet d 0 = MvPolynomial.X pos10 := by
  have : Subsingleton {j : Fin 2 // j ≠ 0} := ⟨by decide⟩
  have h0 : ((rowEquiv (0 : Fin 2)).symm ⟨1, by decide⟩ : ℕ) = 0 := by
    have := ((rowEquiv (0 : Fin 2)).symm ⟨1, by decide⟩).2
    omega
  rw [cofactorDet, Matrix.det_eq_elem_of_subsingleton _ (⟨1, by decide⟩ : {j : Fin 2 // j ≠ 0}),
    cofactorMatrix, Matrix.of_apply, h0, rowCofactor, Matrix.adjugate_fin_two]
  simp [Matrix.charmatrix_apply, genericMatrix, pos10]

/-- Negative: it is not given by the other variable. -/
theorem cofactorDet_no (d : Fin 2 → ZMod 3) : cofactorDet d 0 ≠ MvPolynomial.X pos01 := by
  rw [cofactorDet_yes]
  intro h
  exact absurd (MvPolynomial.X_injective h) (by decide)

section Tangent

variable {κ : Type*} [Field κ] [Algebra (ZMod 3) κ]
  [Algebra (MvPolynomial (OffDiag 2) (ZMod 3)) κ]
  [IsScalarTower (ZMod 3) (MvPolynomial (OffDiag 2) (ZMod 3)) κ]

/-- Affirmative: the differential of a variable is the coordinate of the tangent vector. -/
theorem differentialAt_yes (w : OffDiag 2 → κ) :
    differentialAt (F := ZMod 3) (MvPolynomial.X pos01) w = w pos01 :=
  MvPolynomial.mkDerivation_X _ _ _

/-- Negative: the differential of a constant is not `1` at any tangent vector. -/
theorem differentialAt_no (c : ZMod 3) (w : OffDiag 2 → κ) :
    differentialAt (F := ZMod 3) (MvPolynomial.C c) w ≠ 1 := by
  have h : differentialAt (F := ZMod 3) (MvPolynomial.C c) w = 0 :=
    (MvPolynomial.mkDerivation (ZMod 3) w).map_algebraMap c
  rw [h]
  exact zero_ne_one

/-- At the point `x₀₁ = 1`, `x₁₀ = 0` of `x₀₁ x₁₀ = 0` a tangent vector is one with `w₁₀ = 0`.
So `tangentAt` contains some vectors and not others. -/
theorem tangentAt_iff
    (h01 : algebraMap (MvPolynomial (OffDiag 2) (ZMod 3)) κ (MvPolynomial.X pos01) = 1)
    (h10 : algebraMap (MvPolynomial (OffDiag 2) (ZMod 3)) κ (MvPolynomial.X pos10) = 0)
    (w : OffDiag 2 → κ) :
    w ∈ tangentAt κ (fun _ : Fin 2 => (0 : ZMod 3)) ↔ w pos10 = 0 := by
  have hdet := Matrix.det_eq_sign_charpoly_coeff (genericMatrix (fun _ : Fin 2 => (0 : ZMod 3)))
  have hval : (genericMatrix (fun _ : Fin 2 => (0 : ZMod 3))).charpoly.coeff 0 =
      -(MvPolynomial.X pos01 * MvPolynomial.X pos10) := by
    rw [Matrix.det_fin_two] at hdet
    simpa [genericMatrix] using hdet.symm
  have hd : differentialAt (F := ZMod 3)
      ((genericMatrix (fun _ : Fin 2 => (0 : ZMod 3))).charpoly.coeff 0) w = -w pos10 := by
    rw [hval]
    change MvPolynomial.mkDerivation (ZMod 3) w _ = _
    rw [map_neg, Derivation.leibniz, MvPolynomial.mkDerivation_X, MvPolynomial.mkDerivation_X,
      Algebra.smul_def, Algebra.smul_def, h01, h10]
    simp
  rw [tangentAt, LinearMap.mem_ker]
  constructor
  · intro h
    have h1 : differentialAt (F := ZMod 3)
      ((genericMatrix (fun _ : Fin 2 => (0 : ZMod 3))).charpoly.coeff 0) w = 0 :=
      congrFun h (0 : Fin 1)
    rwa [hd, neg_eq_zero] at h1
  · intro h
    funext k
    have hk : (k : ℕ) = 0 := by omega
    change differentialAt (F := ZMod 3)
      ((genericMatrix (fun _ : Fin 2 => (0 : ZMod 3))).charpoly.coeff k) w = 0
    rw [hk, hd, h, neg_zero]

end Tangent

end NilpotentMatricesPrescribedDiagonalCount.DefinitionTests
