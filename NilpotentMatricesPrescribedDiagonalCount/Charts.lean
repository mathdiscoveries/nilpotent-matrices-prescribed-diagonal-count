/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NilpotentMatricesPrescribedDiagonalCount.Defs
public import NilpotentMatricesPrescribedDiagonalCount.RowExpansion
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Rational charts of `𝒩_d`

Fix a row `i`. The `n - 1` equations of `𝒩_d` are affine-linear in the off-diagonal entries of
row `i`, with coefficient matrix the cofactor matrix, which only involves the other rows. Where the
determinant of that matrix is invertible, row `i` is determined by the other rows. So the open set
is isomorphic to a basic open set of an affine space.
-/

@[expose] public section

set_option autoImplicit false

namespace NilpotentMatricesPrescribedDiagonalCount

open MvPolynomial

variable {F : Type*} [Field F] {n : ℕ}

/-- The off-diagonal positions outside row `i`. -/
abbrev OffRow (n : ℕ) (i : Fin n) : Type := {q : OffDiag n // q.1.1 ≠ i}

/-- The generic matrix with the off-diagonal entries of row `i` replaced by zero. -/
noncomputable def rowlessMatrix (d : Fin n → F) (i : Fin n) :
    Matrix (Fin n) (Fin n) (MvPolynomial (OffRow n i) F) :=
  Matrix.of fun a b =>
    if h : a ≠ b ∧ a ≠ i then X ⟨⟨(a, b), h.1⟩, h.2⟩ else if a = b then C (d a) else 0

/-- The determinant that defines the `i`-th chart, in the coordinates outside row `i`. -/
noncomputable def chartDet (d : Fin n → F) (i : Fin n) : MvPolynomial (OffRow n i) F :=
  (cofactorMatrix (rowlessMatrix d i) i).det

/-- The determinant that defines the `i`-th chart, in all coordinates. -/
noncomputable def cofactorDet (d : Fin n → F) (i : Fin n) : MvPolynomial (OffDiag n) F :=
  (cofactorMatrix (genericMatrix d) i).det

/-- The coordinate ring of the `i`-th chart, a localization of a polynomial ring. -/
abbrev ChartRing (d : Fin n → F) (i : Fin n) : Type _ := Localization.Away (chartDet d i)

section Transfer

variable {T : Type*} [CommRing T] [Algebra F T] {d : Fin n → F} {i : Fin n}

theorem rowlessMatrix_transfer (g : MvPolynomial (OffRow n i) F →ₐ[F] T)
    (A : Matrix (Fin n) (Fin n) T) (hA : ∀ q : OffRow n i, A q.1.1.1 q.1.1.2 = g (X q))
    (hd : ∀ a, A a a = algebraMap F T (d a)) (a : Fin n) (ha : a ≠ i) (b : Fin n) :
    A a b = (rowlessMatrix d i).map g a b := by
  rw [Matrix.map_apply, rowlessMatrix, Matrix.of_apply]
  by_cases h : a = b
  · subst h
    simp only [ne_eq, not_true_eq_false, false_and, dite_false, ite_true, hd]
    exact (g.commutes (d a)).symm
  · rw [dite_eq_left ⟨h, ha⟩]
    exact hA ⟨⟨(a, b), h⟩, ha⟩

theorem cofactorMatrix_transfer (g : MvPolynomial (OffRow n i) F →ₐ[F] T)
    (A : Matrix (Fin n) (Fin n) T) (hA : ∀ q : OffRow n i, A q.1.1.1 q.1.1.2 = g (X q))
    (hd : ∀ a, A a a = algebraMap F T (d a)) :
    cofactorMatrix A i = (cofactorMatrix (rowlessMatrix d i) i).map g := by
  rw [cofactorMatrix_congr (rowlessMatrix_transfer g A hA hd)]
  exact cofactorMatrix_map g.toRingHom _ i

theorem rowConst_transfer (g : MvPolynomial (OffRow n i) F →ₐ[F] T)
    (A : Matrix (Fin n) (Fin n) T) (hA : ∀ q : OffRow n i, A q.1.1.1 q.1.1.2 = g (X q))
    (hd : ∀ a, A a a = algebraMap F T (d a)) :
    rowConst A i = g ∘ rowConst (rowlessMatrix d i) i := by
  rw [rowConst_congr (rowlessMatrix_transfer g A hA hd)]
  · exact rowConst_map g.toRingHom _ i
  · rw [hd, Matrix.map_apply, rowlessMatrix, Matrix.of_apply, dite_eq_right (by simp),
      ite_eq_left rfl]
    exact (g.commutes (d i)).symm

theorem cofactorMatrix_transfer_det (g : MvPolynomial (OffRow n i) F →ₐ[F] T)
    (A : Matrix (Fin n) (Fin n) T) (hA : ∀ q : OffRow n i, A q.1.1.1 q.1.1.2 = g (X q))
    (hd : ∀ a, A a a = algebraMap F T (d a)) :
    (cofactorMatrix A i).det = g (chartDet d i) := by
  rw [cofactorMatrix_transfer g A hA hd, chartDet]
  exact (AlgHom.map_det g _).symm

end Transfer

theorem genericMatrix_diag_apply (d : Fin n → F) (a : Fin n) : genericMatrix d a a = C (d a) := by
  simp [genericMatrix]

theorem genericMatrix_offDiag_apply (d : Fin n → F) (q : OffDiag n) :
    genericMatrix d q.1.1 q.1.2 = X q := by
  obtain ⟨⟨a, b⟩, h⟩ := q
  have h' : a ≠ b := h
  simp [genericMatrix, h']

/-- `cofactorDet` is `chartDet` with the variables of row `i` added. -/
theorem cofactorDet_eq_rename (d : Fin n → F) (i : Fin n) :
    cofactorDet d i = rename Subtype.val (chartDet d i) := by
  refine cofactorMatrix_transfer_det (rename Subtype.val) (genericMatrix d) (fun q => ?_)
    (genericMatrix_diag_apply d)
  rw [genericMatrix_offDiag_apply, rename_X]

/-- Row `i` on the `i`-th chart. -/
noncomputable def chartRow (d : Fin n → F) (i : Fin n) : {j : Fin n // j ≠ i} → ChartRing d i :=
  ((cofactorMatrix (rowlessMatrix d i) i).map
    (algebraMap (MvPolynomial (OffRow n i) F) (ChartRing d i)))⁻¹.mulVec
    (algebraMap (MvPolynomial (OffRow n i) F) (ChartRing d i) ∘ rowConst (rowlessMatrix d i) i)

theorem mulVec_chartRow (d : Fin n → F) (i : Fin n) :
    ((cofactorMatrix (rowlessMatrix d i) i).map
      (algebraMap (MvPolynomial (OffRow n i) F) (ChartRing d i))).mulVec (chartRow d i) =
      algebraMap (MvPolynomial (OffRow n i) F) (ChartRing d i) ∘
        rowConst (rowlessMatrix d i) i := by
  rw [chartRow, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv, Matrix.one_mulVec]
  have h := RingHom.map_det (algebraMap (MvPolynomial (OffRow n i) F) (ChartRing d i))
    (cofactorMatrix (rowlessMatrix d i) i)
  rw [RingHom.mapMatrix_apply] at h
  rw [← h]
  exact IsLocalization.Away.algebraMap_isUnit (chartDet d i)

/-- The parametrization of the `i`-th chart. -/
noncomputable def chartParam (d : Fin n → F) (i : Fin n) :
    MvPolynomial (OffDiag n) F →ₐ[F] ChartRing d i :=
  aeval fun q => if h : q.1.1 ≠ i then
      algebraMap (MvPolynomial (OffRow n i) F) (ChartRing d i) (X ⟨q, h⟩)
    else chartRow d i ⟨q.1.2, fun h' => q.2 ((not_not.mp h).trans h'.symm)⟩

theorem chartParam_X_of_ne (d : Fin n → F) (i : Fin n) (q : OffRow n i) :
    chartParam d i (X q.1) =
      algebraMap (MvPolynomial (OffRow n i) F) (ChartRing d i) (X q) := by
  rw [chartParam, aeval_X, dite_eq_left q.2]

theorem chartParam_X_row (d : Fin n → F) (i : Fin n) (j : {j : Fin n // j ≠ i}) :
    chartParam d i (X ⟨(i, j), j.2.symm⟩) = chartRow d i j := by
  rw [chartParam, aeval_X, dite_eq_right (by simp)]

theorem chartParam_rename (d : Fin n → F) (i : Fin n) (f : MvPolynomial (OffRow n i) F) :
    chartParam d i (rename Subtype.val f) =
      algebraMap (MvPolynomial (OffRow n i) F) (ChartRing d i) f := by
  have h : (chartParam d i).comp (rename Subtype.val) =
      IsScalarTower.toAlgHom F (MvPolynomial (OffRow n i) F) (ChartRing d i) := by
    ext q
    rw [AlgHom.comp_apply, rename_X, chartParam_X_of_ne]
    rfl
  exact DFunLike.congr_fun h f

/-- The equations of `𝒩_d` hold on the chart. -/
theorem nilpotentIdeal_le_ker_chartParam (d : Fin n → F) (i : Fin n) :
    nilpotentIdeal d ≤ RingHom.ker (chartParam d i) := by
  rw [nilpotentIdeal, Ideal.span_le]
  rintro _ ⟨k, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker]
  let g := IsScalarTower.toAlgHom F (MvPolynomial (OffRow n i) F) (ChartRing d i)
  let A := (genericMatrix d).map (chartParam d i)
  have hA : ∀ q : OffRow n i, A q.1.1.1 q.1.1.2 = g (X q) := fun q => by
    simp only [A, Matrix.map_apply]
    rw [genericMatrix_offDiag_apply, chartParam_X_of_ne]
    rfl
  have hd : ∀ a, A a a = algebraMap F (ChartRing d i) (d a) := fun a => by
    simp only [A, Matrix.map_apply]
    rw [genericMatrix_diag_apply]
    exact (chartParam d i).commutes (d a)
  have h1 : chartParam d i ((genericMatrix d).charpoly.coeff k) = A.charpoly.coeff k := by
    have := Matrix.charpoly_map (genericMatrix d) (chartParam d i).toRingHom
    have h2 := congrArg (fun p => Polynomial.coeff p k) this
    simp only [Polynomial.coeff_map] at h2
    exact h2.symm
  have h2 := charpoly_coeff_row A i (rowEquiv i k)
  rw [Equiv.symm_apply_apply] at h2
  rw [h1, h2, rowConst_transfer g A hA hd, cofactorMatrix_transfer g A hA hd]
  have h3 : (fun j : {j : Fin n // j ≠ i} => A i j) = chartRow d i := by
    funext j
    simp only [A, Matrix.map_apply]
    rw [← chartParam_X_row, ← genericMatrix_offDiag_apply d ⟨(i, j), j.2.symm⟩]
  rw [h3]
  have h4 := congrFun (mulVec_chartRow d i) (rowEquiv i k)
  exact sub_eq_zero.mpr h4.symm

/-- The function on `𝒩_d` that defines the `i`-th chart. -/
noncomputable def chartFun (d : Fin n → F) (i : Fin n) : NilpotentCoordRing d :=
  Ideal.Quotient.mk (nilpotentIdeal d) (cofactorDet d i)

/-- The `i`-th chart as a map to `𝒩_d`. -/
noncomputable def chartMap (d : Fin n → F) (i : Fin n) :
    NilpotentCoordRing d →ₐ[F] ChartRing d i :=
  Ideal.Quotient.liftₐ (nilpotentIdeal d) (chartParam d i)
    (fun f hf => nilpotentIdeal_le_ker_chartParam d i hf)

theorem isUnit_chartMap (d : Fin n → F) (i : Fin n) : IsUnit (chartMap d i (chartFun d i)) := by
  change IsUnit (chartParam d i (cofactorDet d i))
  rw [cofactorDet_eq_rename, chartParam_rename]
  exact IsLocalization.Away.algebraMap_isUnit (chartDet d i)

/-- From the localization of the coordinate ring to the chart. -/
noncomputable def chartHom (d : Fin n → F) (i : Fin n) :
    Localization.Away (chartFun d i) →ₐ[F] ChartRing d i :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (chartFun d i)) (f := chartMap d i) (by
    rintro ⟨_, m, rfl⟩
    rw [map_pow]
    exact (isUnit_chartMap d i).pow m)

/-- The coordinates outside row `i` as functions on the localization. -/
noncomputable def chartCoord (d : Fin n → F) (i : Fin n) :
    MvPolynomial (OffRow n i) F →ₐ[F] Localization.Away (chartFun d i) :=
  ((IsScalarTower.toAlgHom F (NilpotentCoordRing d) (Localization.Away (chartFun d i))).comp
    (Ideal.Quotient.mkₐ F (nilpotentIdeal d))).comp (rename Subtype.val)

theorem isUnit_chartCoord (d : Fin n → F) (i : Fin n) : IsUnit (chartCoord d i (chartDet d i)) := by
  change IsUnit (algebraMap (NilpotentCoordRing d) (Localization.Away (chartFun d i))
    (Ideal.Quotient.mk (nilpotentIdeal d) (rename Subtype.val (chartDet d i))))
  rw [← cofactorDet_eq_rename]
  exact IsLocalization.Away.algebraMap_isUnit (chartFun d i)

/-- From the chart to the localization of the coordinate ring. -/
noncomputable def chartInv (d : Fin n → F) (i : Fin n) :
    ChartRing d i →ₐ[F] Localization.Away (chartFun d i) :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (chartDet d i)) (f := chartCoord d i) (by
    rintro ⟨_, m, rfl⟩
    rw [map_pow]
    exact (isUnit_chartCoord d i).pow m)

theorem chartHom_algebraMap (d : Fin n → F) (i : Fin n) (x : NilpotentCoordRing d) :
    chartHom d i (algebraMap _ _ x) = chartMap d i x :=
  IsLocalization.lift_eq _ x

theorem chartInv_algebraMap (d : Fin n → F) (i : Fin n) (x : MvPolynomial (OffRow n i) F) :
    chartInv d i (algebraMap _ _ x) = chartCoord d i x :=
  IsLocalization.lift_eq _ x

/-- Row `i` in the localization is given by the chart. -/
theorem chartInv_chartRow (d : Fin n → F) (i : Fin n) (j : {j : Fin n // j ≠ i}) :
    chartInv d i (chartRow d i j) =
      algebraMap (NilpotentCoordRing d) (Localization.Away (chartFun d i))
        (Ideal.Quotient.mk (nilpotentIdeal d) (X ⟨(i, j), j.2.symm⟩)) := by
  let π : MvPolynomial (OffDiag n) F →ₐ[F] Localization.Away (chartFun d i) :=
    (IsScalarTower.toAlgHom F (NilpotentCoordRing d) (Localization.Away (chartFun d i))).comp
      (Ideal.Quotient.mkₐ F (nilpotentIdeal d))
  let A := (genericMatrix d).map π
  have hA : ∀ q : OffRow n i, A q.1.1.1 q.1.1.2 = chartCoord d i (X q) := fun q => by
    simp only [A, Matrix.map_apply]
    rw [genericMatrix_offDiag_apply]
    change _ = π (rename Subtype.val (X q))
    rw [rename_X]
  have hd : ∀ a, A a a = algebraMap F _ (d a) := fun a => by
    simp only [A, Matrix.map_apply]
    rw [genericMatrix_diag_apply]
    exact π.commutes (d a)
  have hzero : ∀ k : Fin (n - 1), A.charpoly.coeff k = 0 := by
    intro k
    have h1 := congrArg (fun p => Polynomial.coeff p k)
      (Matrix.charpoly_map (genericMatrix d) π.toRingHom)
    simp only [Polynomial.coeff_map] at h1
    refine h1.trans ?_
    change algebraMap (NilpotentCoordRing d) _ (Ideal.Quotient.mk (nilpotentIdeal d) _) = 0
    have hk : (genericMatrix d).charpoly.coeff k ∈ nilpotentIdeal d := Ideal.subset_span ⟨k, rfl⟩
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hk, map_zero]
  have hM := cofactorMatrix_transfer (chartCoord d i) A hA hd
  have hc := rowConst_transfer (chartCoord d i) A hA hd
  have h1 : (cofactorMatrix A i).mulVec (fun j => A i j) = rowConst A i := by
    funext a
    have := charpoly_coeff_row A i a
    rw [hzero] at this
    exact (sub_eq_zero.mp this.symm).symm
  have h2 : (cofactorMatrix A i).mulVec (chartInv d i ∘ chartRow d i) = rowConst A i := by
    have h3 := congrArg (fun v => chartInv d i ∘ v) (mulVec_chartRow d i)
    rw [hM, hc]
    funext a
    have h4 := congrFun h3 a
    simp only [Function.comp_apply, chartInv_algebraMap] at h4
    rw [Function.comp_apply, ← h4]
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply,
      chartInv_algebraMap, Function.comp_apply]
  have hu : IsUnit (cofactorMatrix A i).det := by
    rw [cofactorMatrix_transfer_det (chartCoord d i) A hA hd]
    exact isUnit_chartCoord d i
  have h3 : chartInv d i ∘ chartRow d i = fun j : {j : Fin n // j ≠ i} => A i j := by
    have h4 := congrArg ((cofactorMatrix A i)⁻¹.mulVec) (h2.trans h1.symm)
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu,
      Matrix.one_mulVec, Matrix.one_mulVec] at h4
  refine (congrFun h3 j).trans ?_
  simp only [A, Matrix.map_apply]
  rw [genericMatrix_offDiag_apply d ⟨(i, j), j.2.symm⟩]
  rfl

/-- To prove that `chartInv` and `chartHom` are inverse on the localized rings, we first
compute `chartInv` after `chartParam` on a polynomial representative. This gives the image
of its residue class in the localized coordinate ring. -/
theorem chartInv_chartParam (d : Fin n → F) (i : Fin n) (f : MvPolynomial (OffDiag n) F) :
    chartInv d i (chartParam d i f) =
      algebraMap (NilpotentCoordRing d) (Localization.Away (chartFun d i))
        (Ideal.Quotient.mk (nilpotentIdeal d) f) := by
  let π : MvPolynomial (OffDiag n) F →ₐ[F] Localization.Away (chartFun d i) :=
    (IsScalarTower.toAlgHom F (NilpotentCoordRing d) (Localization.Away (chartFun d i))).comp
      (Ideal.Quotient.mkₐ F (nilpotentIdeal d))
  have h : (chartInv d i).comp (chartParam d i) = π := by
    apply MvPolynomial.algHom_ext
    intro q
    rw [AlgHom.comp_apply]
    by_cases h : q.1.1 ≠ i
    · have h1 := chartParam_X_of_ne d i ⟨q, h⟩
      rw [h1, chartInv_algebraMap]
      change π (rename Subtype.val (X ⟨q, h⟩)) = _
      rw [rename_X]
    · obtain ⟨⟨a, b⟩, hq⟩ := q
      obtain rfl : a = i := not_not.mp h
      have hb : b ≠ a := fun h' => hq h'.symm
      have h1 := chartParam_X_row d a ⟨b, hb⟩
      rw [h1, chartInv_chartRow]
      rfl
  exact DFunLike.congr_fun h f

theorem chartInv_chartMap (d : Fin n → F) (i : Fin n) (x : NilpotentCoordRing d) :
    chartInv d i (chartMap d i x) =
      algebraMap (NilpotentCoordRing d) (Localization.Away (chartFun d i)) x := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact chartInv_chartParam d i f

theorem chartHom_chartCoord (d : Fin n → F) (i : Fin n) (f : MvPolynomial (OffRow n i) F) :
    chartHom d i (chartCoord d i f) =
      algebraMap (MvPolynomial (OffRow n i) F) (ChartRing d i) f := by
  have h := chartHom_algebraMap d i (Ideal.Quotient.mk (nilpotentIdeal d) (rename Subtype.val f))
  exact h.trans (chartParam_rename d i f)

theorem chartInv_chartHom (d : Fin n → F) (i : Fin n) (x : Localization.Away (chartFun d i)) :
    chartInv d i (chartHom d i x) = x := by
  have h : (chartInv d i).toRingHom.comp (chartHom d i).toRingHom = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (chartFun d i))
    refine RingHom.ext fun y => ?_
    exact (congrArg (chartInv d i) (chartHom_algebraMap d i y)).trans (chartInv_chartMap d i y)
  exact DFunLike.congr_fun h x

theorem chartHom_chartInv (d : Fin n → F) (i : Fin n) (x : ChartRing d i) :
    chartHom d i (chartInv d i x) = x := by
  have h : (chartHom d i).toRingHom.comp (chartInv d i).toRingHom = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (chartDet d i))
    refine RingHom.ext fun y => ?_
    exact (congrArg (chartHom d i) (chartInv_algebraMap d i y)).trans (chartHom_chartCoord d i y)
  exact DFunLike.congr_fun h x

/-- **The chart.** The localization of `F[𝒩_d]` at the chart function is a localization of a
polynomial ring in the entries outside row `i`. -/
noncomputable def chartEquiv (d : Fin n → F) (i : Fin n) :
    Localization.Away (chartFun d i) ≃ₐ[F] ChartRing d i :=
  { chartHom d i with
    invFun := chartInv d i
    left_inv := chartInv_chartHom d i
    right_inv := chartHom_chartInv d i }

/-- A polynomial that vanishes on the chart is killed in `F[𝒩_d]` by a power of the chart
function. -/
theorem exists_pow_mul_mem_of_chartParam_eq_zero (d : Fin n → F) (i : Fin n)
    (f : MvPolynomial (OffDiag n) F) (hf : chartParam d i f = 0) :
    ∃ N : ℕ, cofactorDet d i ^ N * f ∈ nilpotentIdeal d := by
  have h1 : algebraMap (NilpotentCoordRing d) (Localization.Away (chartFun d i))
      (Ideal.Quotient.mk (nilpotentIdeal d) f) = 0 := by
    rw [← chartInv_chartParam, hf, map_zero]
  obtain ⟨⟨_, N, rfl⟩, hN⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (chartFun d i)) _ _).mp h1
  refine ⟨N, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_mul, map_pow]
  exact hN

end NilpotentMatricesPrescribedDiagonalCount
