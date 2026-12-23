/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NilpotentMatricesPrescribedDiagonalCount.Charts
public import NilpotentMatricesPrescribedDiagonalCount.ChartsMeet
public import NilpotentMatricesPrescribedDiagonalCount.Dimension
public import NilpotentMatricesPrescribedDiagonalCount.ZeroLocus

/-!
# `𝒩_d` is geometrically integral for `n ≥ 3`

Here `d` has sum zero. Over an algebraically closed field, every associated prime of the coordinate
ring has coheight at least `(n - 1)²`, so it misses an entry of the `(n - 1)`-st power of the
universal matrix, hence one of the chart determinants. An associated prime that misses the `i`-th
chart determinant is the kernel of the `i`-th chart. For `n ≥ 3` any two charts have a common point,
so all these kernels agree, and the ideal of `𝒩_d` equals this one prime. Base change gives every
field.
-/

@[expose] public section

set_option autoImplicit false

namespace NilpotentMatricesPrescribedDiagonalCount

open MvPolynomial TensorProduct

section Points

variable {F : Type*} [Field F] {n : ℕ} {K : Type*} [Field K] [Algebra F K]

/-- For trace-zero `d`, a point of `𝒩_d` over `K` gives a nilpotent matrix over `K`. -/
theorem genericMatrix_map_pow_eq_zero (d : Fin n → F) (hd : (∑ i : Fin n, d i) = 0)
    (φ : MvPolynomial (OffDiag n) F →ₐ[F] K) (hφ : ∀ f ∈ nilpotentIdeal d, φ f = 0) :
    ((genericMatrix d).map φ) ^ n = 0 := by
  have hdiag : Matrix.diag ((genericMatrix d).map φ) = fun i => algebraMap F K (d i) := by
    funext i
    rw [Matrix.diag_apply, Matrix.map_apply, genericMatrix_diag_apply]
    exact φ.commutes (d i)
  have hae : (aeval (fun q : OffDiag n => (genericMatrix d).map φ q.1.1 q.1.2) :
      MvPolynomial (OffDiag n) F →ₐ[F] K) = φ := by
    ext q
    rw [aeval_X, Matrix.map_apply, genericMatrix_offDiag_apply]
  rw [← nilpotentIdeal_zeros d hd _ hdiag, hae]
  exact hφ

/-- For trace-zero `d`, at a point of `𝒩_d` where the entry `(j, i)` of the `(n - 1)`-st power does
not vanish, the `i`-th chart determinant does not vanish. -/
theorem cofactorDet_ne_zero_of_pow (d : Fin n → F) (hd : (∑ i : Fin n, d i) = 0)
    (φ : MvPolynomial (OffDiag n) F →ₐ[F] K) (hφ : ∀ f ∈ nilpotentIdeal d, φ f = 0)
    (i j : Fin n) (h : φ ((genericMatrix d ^ (n - 1)) j i) ≠ 0) : φ (cofactorDet d i) ≠ 0 := by
  have hA := genericMatrix_map_pow_eq_zero d hd φ hφ
  have h1 : ((genericMatrix d).map φ) ^ (n - 1) = (genericMatrix d ^ (n - 1)).map φ :=
    (map_pow (φ.toRingHom.mapMatrix) (genericMatrix d) (n - 1)).symm
  have h2 : (cofactorMatrix ((genericMatrix d).map φ) i).det = φ (cofactorDet d i) := by
    have h3 : cofactorMatrix ((genericMatrix d).map φ) i = (cofactorMatrix (genericMatrix d) i).map φ :=
      cofactorMatrix_map φ.toRingHom _ i
    rw [h3, cofactorDet]
    exact (AlgHom.map_det φ _).symm
  rw [← h2]
  refine cofactorMatrix_det_ne_zero _ hA ((pow_card_eq_zero_iff_charpoly _).mp hA) i j ?_
  rw [h1]
  exact h

end Points

section Closed

variable {F : Type*} [Field F] {n : ℕ}

/-- For `n ≥ 3` and trace-zero `d` there is a point of `𝒩_d` over `F` that lies in all charts except
possibly one. -/
theorem exists_point_in_charts (hn : 3 ≤ n) (d : Fin n → F) (hd : (∑ i : Fin n, d i) = 0)
    (m : Fin n) : ∃ φ : MvPolynomial (OffDiag n) F →ₐ[F] F, (∀ f ∈ nilpotentIdeal d, φ f = 0) ∧
      ∀ i, i ≠ m → φ (cofactorDet d i) ≠ 0 := by
  obtain ⟨A, hAd, hA, h⟩ := exists_nilpotent_seen_by_all_but hn d hd m
  have hφ := (nilpotentIdeal_zeros d hd A hAd).mpr hA
  refine ⟨aeval (fun p : OffDiag n => A p.1.1 p.1.2), hφ, fun i hi => ?_⟩
  obtain ⟨j, hj⟩ := h i hi
  refine cofactorDet_ne_zero_of_pow d hd _ hφ i j ?_
  have h1 : (genericMatrix d).map (aeval (fun p : OffDiag n => A p.1.1 p.1.2) :
      MvPolynomial (OffDiag n) F →ₐ[F] F) = A := genericMatrix_map_aeval d A hAd
  have h2 := map_pow ((aeval (fun p : OffDiag n => A p.1.1 p.1.2) :
      MvPolynomial (OffDiag n) F →ₐ[F] F).toRingHom.mapMatrix) (genericMatrix d) (n - 1)
  have h3 : (genericMatrix d ^ (n - 1)).map (aeval (fun p : OffDiag n => A p.1.1 p.1.2) :
      MvPolynomial (OffDiag n) F →ₐ[F] F) = A ^ (n - 1) := h2.trans (congrArg (· ^ (n - 1)) h1)
  have h4 := congrFun (congrFun h3 j) i
  rw [Matrix.map_apply] at h4
  rw [h4]
  exact hj

theorem exists_ne_and_ne (hn : 3 ≤ n) (i j : Fin n) : ∃ m : Fin n, i ≠ m ∧ j ≠ m := by
  have h : ({i, j} : Finset (Fin n)).card < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt Finset.card_le_two (by omega)
  obtain ⟨m, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {i, j}) (t := Finset.univ)
    (by rwa [Finset.card_univ])
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, not_or, true_and] at hm
  exact ⟨m, fun h => hm.1 h.symm, fun h => hm.2 h.symm⟩

theorem chartDet_ne_zero (hn : 3 ≤ n) (d : Fin n → F) (hd : (∑ i : Fin n, d i) = 0) (i : Fin n) :
    chartDet d i ≠ 0 := by
  obtain ⟨m, hm, -⟩ := exists_ne_and_ne hn i i
  obtain ⟨φ, -, h⟩ := exists_point_in_charts hn d hd m
  intro h0
  apply h i hm
  rw [cofactorDet_eq_rename, h0, map_zero, map_zero]

theorem chartRing_isDomain (hn : 3 ≤ n) (d : Fin n → F) (hd : (∑ i : Fin n, d i) = 0)
    (i : Fin n) : IsDomain (ChartRing d i) :=
  IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (chartDet_ne_zero hn d hd i))

theorem chartParam_cofactorDet_ne_zero (hn : 3 ≤ n) (d : Fin n → F)
    (hd : (∑ i : Fin n, d i) = 0) (i : Fin n) : chartParam d i (cofactorDet d i) ≠ 0 := by
  have := chartRing_isDomain hn d hd i
  exact (isUnit_chartMap d i).ne_zero

/-- For `n ≥ 3` and trace-zero `d` the kernel of one chart is contained in the kernel of any
other. -/
theorem ker_chartParam_le (hn : 3 ≤ n) (d : Fin n → F) (hd : (∑ i : Fin n, d i) = 0)
    (i j : Fin n) : RingHom.ker (chartParam d j) ≤ RingHom.ker (chartParam d i) := by
  have := chartRing_isDomain hn d hd i
  have hj : chartParam d i (cofactorDet d j) ≠ 0 := by
    intro h0
    obtain ⟨N, hN⟩ := exists_pow_mul_mem_of_chartParam_eq_zero d i _ h0
    obtain ⟨m, hi, hj⟩ := exists_ne_and_ne hn i j
    obtain ⟨φ, hφ, h⟩ := exists_point_in_charts hn d hd m
    have h1 := hφ _ hN
    rw [map_mul, map_pow] at h1
    exact mul_ne_zero (pow_ne_zero N (h i hi)) (h j hj) h1
  intro f hf
  obtain ⟨N, hN⟩ := exists_pow_mul_mem_of_chartParam_eq_zero d j f hf
  have h1 : chartParam d i (cofactorDet d j ^ N * f) = 0 := nilpotentIdeal_le_ker_chartParam d i hN
  rw [map_mul, map_pow] at h1
  exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero N hj)

/-- For `n ≥ 3` and trace-zero `d`, an associated prime that misses the `i`-th chart determinant is
the kernel of the chart. -/
theorem eq_ker_chartParam_of_associatedPrime (hn : 3 ≤ n) (d : Fin n → F)
    (hd : (∑ i : Fin n, d i) = 0) (p : Ideal (MvPolynomial (OffDiag n) F))
    (hp : IsAssociatedPrime p (NilpotentCoordRing d)) (i : Fin n) (hi : cofactorDet d i ∉ p) :
    p = RingHom.ker (chartParam d i) := by
  have := chartRing_isDomain hn d hd i
  have hle := nilpotentIdeal_le_of_associatedPrime d p hp
  obtain ⟨hprime, x, hx⟩ := isAssociatedPrime_iff.mp hp
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hmem : ∀ f, f ∈ p ↔ f * g ∈ nilpotentIdeal d := by
    intro f
    rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot]
    change Ideal.Quotient.mk _ (f * g) = 0 ↔ _
    exact Ideal.Quotient.eq_zero_iff_mem
  have hg : chartParam d i g ≠ 0 := by
    intro h0
    obtain ⟨N, hN⟩ := exists_pow_mul_mem_of_chartParam_eq_zero d i g h0
    exact hi (hprime.mem_of_pow_mem N ((hmem _).mpr hN))
  ext f
  constructor
  · intro hf
    have h1 : chartParam d i (f * g) = 0 := nilpotentIdeal_le_ker_chartParam d i ((hmem f).mp hf)
    rw [map_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_right hg
  · intro hf
    obtain ⟨N, hN⟩ := exists_pow_mul_mem_of_chartParam_eq_zero d i f hf
    exact (hprime.mem_or_mem (hle hN)).resolve_left fun h => hi (hprime.mem_of_pow_mem N h)

/-- Over an algebraically closed field, for `n ≥ 1` and trace-zero `d`, an associated prime misses
some chart determinant. -/
theorem exists_cofactorDet_notMem [IsAlgClosed F] (hn : 1 ≤ n) (d : Fin n → F)
    (hd : (∑ i : Fin n, d i) = 0) (p : Ideal (MvPolynomial (OffDiag n) F))
    (hp : IsAssociatedPrime p (NilpotentCoordRing d)) : ∃ i, cofactorDet d i ∉ p := by
  have hprime := hp.isPrime
  have hle := nilpotentIdeal_le_of_associatedPrime d p hp
  let q : PrimeSpectrum (MvPolynomial (OffDiag n) F) := ⟨p, hprime⟩
  have h1 := le_coheight_of_associatedPrime_coordRing hn d hd q hp
  have h2 := (coheight_le_of_nilpotentIdeal_le hn d hd q hle).2
  have h3 : ∃ j i, (genericMatrix d ^ (n - 1)) j i ∉ p := by
    by_contra hcon
    push Not at hcon
    have h4 := (add_le_add_left h1 1).trans (h2 hcon)
    have h5 : (n - 1) ^ 2 + 1 ≤ (n - 1) ^ 2 := by exact_mod_cast h4
    omega
  obtain ⟨j, i, hij⟩ := h3
  let K := FractionRing (MvPolynomial (OffDiag n) F ⧸ p)
  let ψ : MvPolynomial (OffDiag n) F →ₐ[F] K :=
    (IsScalarTower.toAlgHom F (MvPolynomial (OffDiag n) F ⧸ p) K).comp (Ideal.Quotient.mkₐ F p)
  have hψ : ∀ f, ψ f = 0 ↔ f ∈ p := by
    intro f
    change algebraMap (MvPolynomial (OffDiag n) F ⧸ p) K (Ideal.Quotient.mk p f) = 0 ↔ _
    rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨i, fun h => ?_⟩
  exact cofactorDet_ne_zero_of_pow d hd ψ (fun f hf => (hψ f).mpr (hle hf)) i j
    (fun h0 => hij ((hψ _).mp h0)) ((hψ _).mpr h)

/-- Over an algebraically closed field the ideal of `𝒩_d` is prime for `n ≥ 3` and trace-zero
`d`. -/
theorem nilpotentIdeal_isPrime_of_isAlgClosed [IsAlgClosed F] (hn : 3 ≤ n) (d : Fin n → F)
    (hd : (∑ i : Fin n, d i) = 0) : (nilpotentIdeal d).IsPrime := by
  let i : Fin n := ⟨0, by omega⟩
  have := chartRing_isDomain hn d hd i
  have hker : ∀ p, IsAssociatedPrime p (NilpotentCoordRing d) →
      p = RingHom.ker (chartParam d i) := by
    intro p hp
    obtain ⟨j, hj⟩ := exists_cofactorDet_notMem (by omega) d hd p hp
    rw [eq_ker_chartParam_of_associatedPrime hn d hd p hp j hj]
    exact le_antisymm (ker_chartParam_le hn d hd i j) (ker_chartParam_le hn d hd j i)
  have hreg : ∀ g : NilpotentCoordRing d, cofactorDet d i • g = 0 → g = 0 := by
    intro g hg
    by_contra hne
    obtain ⟨p, hp, hle⟩ :=
      exists_le_isAssociatedPrime_of_isNoetherianRing (MvPolynomial (OffDiag n) F) g hne
    have h1 : cofactorDet d i ∈ p := hle (by
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
      exact hg)
    rw [hker p hp] at h1
    exact chartParam_cofactorDet_ne_zero hn d hd i h1
  have hpow : ∀ (N : ℕ) (f : MvPolynomial (OffDiag n) F),
      cofactorDet d i ^ N * f ∈ nilpotentIdeal d → f ∈ nilpotentIdeal d := by
    intro N
    induction N with
    | zero => intro f hf; simpa using hf
    | succ N ih =>
      intro f hf
      refine ih f ?_
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      apply hreg
      change Ideal.Quotient.mk _ (cofactorDet d i * (cofactorDet d i ^ N * f)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, ← mul_assoc, ← pow_succ']
      exact hf
  have heq : nilpotentIdeal d = RingHom.ker (chartParam d i) := by
    refine le_antisymm (nilpotentIdeal_le_ker_chartParam d i) fun f hf => ?_
    obtain ⟨N, hN⟩ := exists_pow_mul_mem_of_chartParam_eq_zero d i f hf
    exact hpow N f hN
  rw [heq]
  exact RingHom.ker_isPrime _

end Closed

/-- **`𝒩_d` is geometrically integral for `n ≥ 3`** and trace-zero `d`. -/
theorem nilpotentCoordRing_geometrically_integral {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n)
    (d : Fin n → F) (hd : (∑ i : Fin n, d i) = 0) (L : Type*) [Field L] [Algebra F L] :
    IsDomain (TensorProduct F L (NilpotentCoordRing d)) := by
  let dL : Fin n → L := fun i => algebraMap F L (d i)
  have hdL : (∑ i : Fin n, dL i) = 0 := by rw [← map_sum, hd, map_zero]
  let M := AlgebraicClosure L
  let dM : Fin n → M := fun i => algebraMap L M (dL i)
  have hdM : (∑ i : Fin n, dM i) = 0 := by rw [← map_sum, hdL, map_zero]
  have h1 : IsDomain (NilpotentCoordRing dM) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr (nilpotentIdeal_isPrime_of_isAlgClosed hn dM hdM)
  have h2 : IsDomain (M ⊗[L] NilpotentCoordRing dL) :=
    (coordRingBaseChange M dL).toMulEquiv.isDomain _
  have h3 : IsDomain (NilpotentCoordRing dL) :=
    (Algebra.TensorProduct.includeRight_injective (R := L) (A := M) (B := NilpotentCoordRing dL)
      (algebraMap L M).injective).isDomain
      (Algebra.TensorProduct.includeRight : NilpotentCoordRing dL →ₐ[L] _).toRingHom
  exact (coordRingBaseChange L d).toMulEquiv.isDomain _

/-- The coordinate ring of `𝒩_d` is a domain for `n ≥ 3` and trace-zero `d`. -/
theorem nilpotentCoordRing_isDomain {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n)
    (d : Fin n → F) (hd : (∑ i : Fin n, d i) = 0) : IsDomain (NilpotentCoordRing d) := by
  have h := nilpotentCoordRing_geometrically_integral hn d hd F
  exact (Algebra.TensorProduct.lid F (NilpotentCoordRing d)).symm.toMulEquiv.isDomain _

end NilpotentMatricesPrescribedDiagonalCount
