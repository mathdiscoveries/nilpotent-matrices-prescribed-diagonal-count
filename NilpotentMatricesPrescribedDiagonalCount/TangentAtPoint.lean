/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NilpotentMatricesPrescribedDiagonalCount.Irreducible
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.RingTheory.Derivation.Basic

/-!
# The tangent space of `𝒩_d` at a point of smaller nilpotency index

Let `n ≥ 2` and let `d` have sum zero. At a point where the `(n - 1)`-st power of the matrix
vanishes, the constant coefficient of the characteristic polynomial has zero differential. So the
`n - 1` equations impose at most `n - 2` conditions on tangent vectors, and the tangent space has
dimension at least `(n - 1)² + 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace NilpotentMatricesPrescribedDiagonalCount

open MvPolynomial

/-- A derivation that vanishes on an ideal descends to the quotient. -/
theorem exists_derivation_quotient {F P κ : Type*} [Field F] [CommRing P] [Algebra F P]
    (I : Ideal P) [Field κ] [Algebra F κ] [Algebra P κ] [Algebra (P ⧸ I) κ]
    (hκ : ∀ f : P, algebraMap P κ f = algebraMap (P ⧸ I) κ (Ideal.Quotient.mk I f))
    (D : Derivation F P κ) (hD : ∀ f ∈ I, D f = 0) :
    ∃ D' : Derivation F (P ⧸ I) κ, ∀ f, D' (Ideal.Quotient.mk I f) = D f := by
  let s : P ⧸ I → P := Function.surjInv Ideal.Quotient.mk_surjective
  have hs : ∀ x, Ideal.Quotient.mk I (s x) = x :=
    Function.surjInv_eq Ideal.Quotient.mk_surjective
  have key : ∀ f g : P, Ideal.Quotient.mk I f = Ideal.Quotient.mk I g → D f = D g := by
    intro f g h
    rw [← sub_eq_zero, ← map_sub]
    exact hD _ (Ideal.Quotient.eq.mp h)
  have hsmul : ∀ (f : P) (y : κ), Ideal.Quotient.mk I f • y = f • y := by
    intro f y
    rw [Algebra.smul_def, Algebra.smul_def, hκ]
  let L : (P ⧸ I) →ₗ[F] κ :=
    { toFun := fun x => D (s x)
      map_add' := fun x y => by
        rw [← map_add]
        exact key _ _ (by rw [hs, map_add, hs, hs])
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← D.map_smul]
        refine key _ _ ?_
        rw [hs]
        change _ = Ideal.Quotient.mkₐ F I (c • s x)
        rw [map_smul]
        exact congrArg (c • ·) (hs x).symm }
  refine ⟨Derivation.mk' L fun x y => ?_, fun f => key _ _ (hs _)⟩
  change D (s (x * y)) = x • D (s y) + y • D (s x)
  rw [key (s (x * y)) (s x * s y) (by rw [hs, map_mul, hs, hs]), D.leibniz, ← hsmul, ← hsmul, hs,
    hs]

section Tangent

variable {F : Type*} [Field F] {κ : Type*} [Field κ] [Algebra F κ]

section Differential

variable {σ : Type*} [Algebra (MvPolynomial σ F) κ] [IsScalarTower F (MvPolynomial σ F) κ]

/-- The differential of a polynomial at a point, as a linear form in the tangent vector. -/
noncomputable def differentialAt (f : MvPolynomial σ F) : (σ → κ) →ₗ[κ] κ where
  toFun w := mkDerivation F w f
  map_add' v w := by
    have h : mkDerivation F (v + w) = mkDerivation F v + mkDerivation F w := by
      apply derivation_ext
      intro q
      simp only [mkDerivation_X, Derivation.add_apply, Pi.add_apply]
    rw [h, Derivation.add_apply]
  map_smul' c w := by
    have h : mkDerivation F (c • w) = c • mkDerivation F w := by
      apply derivation_ext
      intro q
      simp only [mkDerivation_X, Derivation.smul_apply, Pi.smul_apply]
    rw [h, Derivation.smul_apply, RingHom.id_apply]

end Differential

variable {n : ℕ} [Algebra (MvPolynomial (OffDiag n) F) κ]
  [IsScalarTower F (MvPolynomial (OffDiag n) F) κ]

/-- A derivation that vanishes on the variables outside row `i` vanishes on every polynomial in
these variables. -/
theorem derivation_rename_offRow (i : Fin n) (D : Derivation F (MvPolynomial (OffDiag n) F) κ)
    (hD : ∀ q : OffDiag n, q.1.1 ≠ i → D (X q) = 0) (g : MvPolynomial (OffRow n i) F) :
    D (rename Subtype.val g) = 0 := by
  classical
  apply derivation_eq_zero_of_forall_mem_vars
  intro q hq
  obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hq)
  exact hD _ r.2

/-- For `n ≥ 2` and trace-zero `d`, the constant coefficient of the characteristic polynomial has
zero differential at a nilpotent matrix whose `(n - 1)`-st power vanishes. -/
theorem differentialAt_coeff_zero (hn : 2 ≤ n) (d : Fin n → F) (hd : (∑ i : Fin n, d i) = 0)
    (hI : ∀ f ∈ nilpotentIdeal d, algebraMap (MvPolynomial (OffDiag n) F) κ f = 0)
    (hpow : ∀ i j, algebraMap (MvPolynomial (OffDiag n) F) κ ((genericMatrix d ^ (n - 1)) i j) = 0) :
    differentialAt (κ := κ) ((genericMatrix d).charpoly.coeff 0) = 0 := by
  classical
  let φ : MvPolynomial (OffDiag n) F →ₐ[F] κ := IsScalarTower.toAlgHom F _ κ
  have hA : ((genericMatrix d).map φ) ^ n = 0 := genericMatrix_map_pow_eq_zero d hd φ hI
  have hχ := (pow_card_eq_zero_iff_charpoly _).mp hA
  have hpow' : ((genericMatrix d).map φ) ^ (n - 1) = 0 := by
    have h1 : ((genericMatrix d).map φ) ^ (n - 1) = (genericMatrix d ^ (n - 1)).map φ :=
      (map_pow (φ.toRingHom.mapMatrix) (genericMatrix d) (n - 1)).symm
    rw [h1]
    ext i j
    exact hpow i j
  refine LinearMap.pi_ext fun q c => ?_
  change mkDerivation F (Pi.single q c) ((genericMatrix d).charpoly.coeff 0) = 0
  set D := mkDerivation F (Pi.single q c : OffDiag n → κ) with hDdef
  set i := q.1.1 with hi
  have hD : ∀ r : OffDiag n, r.1.1 ≠ i → D (X r) = 0 := by
    intro r hr
    rw [hDdef, mkDerivation_X, Pi.single_eq_of_ne]
    rintro rfl
    exact hr rfl
  let ρ : MvPolynomial (OffRow n i) F →ₐ[F] MvPolynomial (OffDiag n) F := rename Subtype.val
  have hρ : ∀ r : OffRow n i, genericMatrix d r.1.1.1 r.1.1.2 = ρ (X r) := fun r => by
    rw [genericMatrix_offDiag_apply]
    exact (rename_X _ _).symm
  let a : {j : Fin n // j ≠ i} := rowEquiv i ⟨0, by omega⟩
  have ha : (((rowEquiv i).symm a : Fin (n - 1)) : ℕ) = 0 := by
    simp only [a, Equiv.symm_apply_apply]
  have h1 := charpoly_coeff_row (genericMatrix d) i a
  rw [ha] at h1
  rw [h1, rowConst_transfer ρ _ hρ (genericMatrix_diag_apply d),
    cofactorMatrix_transfer ρ _ hρ (genericMatrix_diag_apply d), map_sub, Function.comp_apply,
    derivation_rename_offRow i D hD, zero_sub, neg_eq_zero, Matrix.mulVec, dotProduct, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [D.leibniz]
  have h2 : D ((cofactorMatrix (rowlessMatrix d i) i).map ρ a j) = 0 :=
    derivation_rename_offRow i D hD _
  rw [h2, smul_zero, add_zero, ← cofactorMatrix_transfer ρ _ hρ (genericMatrix_diag_apply d)]
  have h3 : algebraMap (MvPolynomial (OffDiag n) F) κ (cofactorMatrix (genericMatrix d) i a j) =
      cofactorMatrix ((genericMatrix d).map φ) i a j :=
    (congrFun (congrFun (cofactorMatrix_map φ.toRingHom (genericMatrix d) i) a) j).symm
  have h4 : cofactorMatrix ((genericMatrix d).map φ) i a j = 0 := by
    rw [cofactorMatrix, Matrix.of_apply, ha,
      rowCofactor_coeff_of_nilpotent _ hA hχ i j (by omega), Nat.sub_zero, hpow']
    rfl
  rw [Algebra.smul_def, h3, h4, zero_mul]

/-- The tangent space of `𝒩_d` at a point with values in `κ`. -/
noncomputable def tangentAt (κ : Type*) [Field κ] [Algebra F κ]
    [Algebra (MvPolynomial (OffDiag n) F) κ] [IsScalarTower F (MvPolynomial (OffDiag n) F) κ]
    (d : Fin n → F) : Submodule κ (OffDiag n → κ) :=
  LinearMap.ker (LinearMap.pi fun k : Fin (n - 1) =>
    differentialAt (κ := κ) ((genericMatrix d).charpoly.coeff k))

/-- A tangent vector defines a derivation of the coordinate ring. -/
theorem mkDerivation_eq_zero_of_mem_tangentAt (d : Fin n → F)
    (hI : ∀ f ∈ nilpotentIdeal d, algebraMap (MvPolynomial (OffDiag n) F) κ f = 0)
    (w : OffDiag n → κ) (hw : w ∈ tangentAt κ d) (f : MvPolynomial (OffDiag n) F)
    (hf : f ∈ nilpotentIdeal d) : mkDerivation F w f = 0 := by
  have hw' : ∀ k : Fin (n - 1), mkDerivation F w ((genericMatrix d).charpoly.coeff k) = 0 :=
    fun k => congrFun (LinearMap.mem_ker.mp hw) k
  have hf' := hf
  rw [nilpotentIdeal] at hf'
  induction hf' using Submodule.span_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; exact hw' k
  | zero => exact map_zero _
  | add x y hx hy h1 h2 => rw [map_add, h1 hx, h2 hy, add_zero]
  | smul a x hx h1 =>
    rw [smul_eq_mul, Derivation.leibniz, h1 hx, smul_zero, zero_add, Algebra.smul_def, hI x hx,
      zero_mul]

/-- For `n ≥ 2` and trace-zero `d`, at a point where the `(n - 1)`-st power vanishes, the tangent
space has dimension more than `(n - 1)²`. -/
theorem lt_finrank_tangentAt (hn : 2 ≤ n) (d : Fin n → F) (hd : (∑ i : Fin n, d i) = 0)
    (hI : ∀ f ∈ nilpotentIdeal d, algebraMap (MvPolynomial (OffDiag n) F) κ f = 0)
    (hpow : ∀ i j, algebraMap (MvPolynomial (OffDiag n) F) κ ((genericMatrix d ^ (n - 1)) i j) = 0) :
    (n - 1) ^ 2 < Module.finrank κ (tangentAt κ d) := by
  classical
  let Φ : (OffDiag n → κ) →ₗ[κ] (Fin (n - 1) → κ) := LinearMap.pi fun k : Fin (n - 1) =>
    differentialAt (κ := κ) ((genericMatrix d).charpoly.coeff k)
  have h0 := differentialAt_coeff_zero hn d hd hI hpow
  let k0 : Fin (n - 1) := ⟨0, by omega⟩
  have hrange : LinearMap.range Φ ≠ ⊤ := by
    intro htop
    have h1 : (Pi.single k0 1 : Fin (n - 1) → κ) ∈ LinearMap.range Φ := by rw [htop]; trivial
    obtain ⟨w, hw⟩ := h1
    have h2 := congrFun hw k0
    rw [Pi.single_eq_same] at h2
    have h3 : Φ w k0 = 0 := DFunLike.congr_fun h0 w
    rw [h3] at h2
    exact zero_ne_one h2
  have h1 := Submodule.finrank_lt hrange
  have h2 := Φ.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
  rw [Module.finrank_fintype_fun_eq_card, card_offDiag_eq n (by omega)] at h2
  change _ < Module.finrank κ (LinearMap.ker Φ)
  omega

end Tangent

end NilpotentMatricesPrescribedDiagonalCount
