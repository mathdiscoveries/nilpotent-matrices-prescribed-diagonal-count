/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NilpotentMatricesPrescribedDiagonalCount.TangentAtPoint
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Smooth.Locus

/-!
# The smooth locus of `𝒩_d`

For `n ≥ 3` and trace-zero `d` the smooth locus of `𝒩_d` consists of the points where the
`(n - 1)`-st power of the universal matrix does not vanish. Such a point lies in a chart, which is a
localization of a polynomial ring. Conversely, at a smooth point the module of differentials is
free. Its rank equals the dimension of the space of derivations of the function field and is at most
`(n - 1)²`. This bounds the dimension of any space of tangent vectors realized by derivations. Where
the power vanishes, some such space has dimension greater than `(n - 1)²`.
-/

@[expose] public section

set_option autoImplicit false

namespace NilpotentMatricesPrescribedDiagonalCount

open MvPolynomial TensorProduct

section Rank

variable {F R A : Type*} [Field F] [CommRing R] [Algebra F R] [CommRing A] [Algebra F A]
  [Algebra R A] [IsScalarTower F R A]

/-- Over a localization with free differentials, tangent vectors at a point of the localization
form a space of dimension at most the rank. -/
theorem finrank_le_of_basis_kaehler [Algebra.FormallyEtale R A] {κ : Type*} [Field κ]
    [Algebra F κ] [Algebra R κ] [Algebra A κ] [IsScalarTower F R κ] [IsScalarTower F A κ]
    [IsScalarTower R A κ] {ι : Type*} [Fintype ι] (b : Module.Basis ι A (Ω[A⁄F]))
    {σ : Type*} [Fintype σ] (x : σ → R) (W : Submodule κ (σ → κ))
    (hW : ∀ w ∈ W, ∃ D : Derivation F R κ, ∀ q, D (x q) = w q) :
    Module.finrank κ W ≤ Fintype.card ι := by
  let ev : (ι → κ) →ₗ[κ] (σ → κ) :=
    { toFun := fun c q => (b.constr κ c) (KaehlerDifferential.D F A (algebraMap R A (x q)))
      map_add' := fun c c' => by
        funext q
        rw [map_add]
        rfl
      map_smul' := fun a c => by
        funext q
        rw [map_smul]
        rfl }
  have hle : W ≤ LinearMap.range ev := by
    intro w hw
    obtain ⟨D, hD⟩ := hW w hw
    let g : Ω[A⁄F] →ₗ[A] κ := (D.liftKaehlerDifferential.liftBaseChange A) ∘ₗ
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale F R A).symm.toLinearMap
    refine ⟨fun i => g (b i), ?_⟩
    funext q
    change (b.constr κ fun i => g (b i)) _ = w q
    have h1 : (b.constr κ fun i => g (b i)) = g := b.constr_self κ g
    rw [h1, ← hD q]
    change D.liftKaehlerDifferential.liftBaseChange A
      ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale F R A).symm
        (KaehlerDifferential.D F A (algebraMap R A (x q)))) = _
    rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
      LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D]
  calc Module.finrank κ W ≤ Module.finrank κ (LinearMap.range ev) := Submodule.finrank_mono hle
    _ ≤ Module.finrank κ (ι → κ) := LinearMap.finrank_range_le ev
    _ = Fintype.card ι := Module.finrank_fintype_fun_eq_card κ

/-- The rank of free differentials is the dimension of the derivations of the fraction field. -/
theorem finrank_derivation_of_basis_kaehler {K : Type*} [Field K] [Algebra F K] [Algebra A K]
    [IsScalarTower F A K] [IsFractionRing A K] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι A (Ω[A⁄F])) :
    Module.finrank K (Derivation F K K) = Fintype.card ι := by
  have : Algebra.FormallyEtale A K := .of_isLocalization (nonZeroDivisors A)
  let b' := (b.baseChange K).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale F A K)
  rw [← (KaehlerDifferential.linearMapEquivDerivation (M := K) F K).finrank_eq,
    ← Module.finrank_eq_card_basis b']
  exact Subspace.dual_finrank_eq

/-- At a smooth point of an integral scheme the tangent space is at most as large as the space of
derivations of the function field. -/
theorem finrank_le_finrank_derivation_of_smooth {R : Type*} [CommRing R] [IsDomain R] [Algebra F R]
    [Algebra.EssFiniteType F R] (p : Ideal R) [p.IsPrime]
    (hp : Algebra.FormallySmooth F (Localization.AtPrime p)) {σ : Type*} [Fintype σ] (x : σ → R)
    (W : Submodule p.ResidueField (σ → p.ResidueField))
    (hW : ∀ w ∈ W, ∃ D : Derivation F R p.ResidueField, ∀ q, D (x q) = w q) :
    Module.finrank p.ResidueField W ≤
      Module.finrank (FractionRing R) (Derivation F (FractionRing R) (FractionRing R)) := by
  have hfree : Module.Free (Localization.AtPrime p) (Ω[Localization.AtPrime p⁄F]) :=
    Module.free_of_flat_of_isLocalRing
  let b := Module.Free.chooseBasis (Localization.AtPrime p) (Ω[Localization.AtPrime p⁄F])
  have h1 : IsScalarTower F (Localization.AtPrime p) (FractionRing R) := .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply F R (FractionRing R),
      IsScalarTower.algebraMap_apply F R (Localization.AtPrime p),
      ← IsScalarTower.algebraMap_apply R (Localization.AtPrime p) (FractionRing R)]
  have h2 : IsScalarTower F (Localization.AtPrime p) p.ResidueField := .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply F R p.ResidueField,
      IsScalarTower.algebraMap_apply F R (Localization.AtPrime p),
      ← IsScalarTower.algebraMap_apply R (Localization.AtPrime p) p.ResidueField]
  have h3 : Algebra.FormallyEtale R (Localization.AtPrime p) := .of_isLocalization p.primeCompl
  rw [finrank_derivation_of_basis_kaehler (K := FractionRing R) b]
  exact finrank_le_of_basis_kaehler b x W hW

end Rank

section Points

variable {F : Type*} [Field F] {n : ℕ}

/-- For `n ≥ 1` and trace-zero `d`, if the coordinate ring of `𝒩_d` has fraction field `K`, then the
space of `F`-derivations of `K` into itself has dimension at most `(n - 1)²` over `K`. -/
theorem finrank_derivation_functionField_le (hn : 1 ≤ n) (d : Fin n → F)
    (hd : (∑ i : Fin n, d i) = 0) (K : Type*) [Field K] [Algebra F K]
    [Algebra (NilpotentCoordRing d) K] [IsScalarTower F (NilpotentCoordRing d) K]
    [IsFractionRing (NilpotentCoordRing d) K] :
    Module.finrank K (Derivation F K K) ≤ (n - 1) ^ 2 := by
  let ψ : MvPolynomial (OffDiag n) F →ₐ[F] K :=
    (IsScalarTower.toAlgHom F (NilpotentCoordRing d) K).comp
      (Ideal.Quotient.mkₐ F (nilpotentIdeal d))
  have hψ : ∀ f ∈ nilpotentIdeal d, ψ f = 0 := by
    intro f hf
    change algebraMap (NilpotentCoordRing d) K (Ideal.Quotient.mk (nilpotentIdeal d) f) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
  let A : Matrix (Fin n) (Fin n) K := (genericMatrix d).map ψ
  have hA : A ^ n = 0 := genericMatrix_map_pow_eq_zero d hd ψ hψ
  have hmem : ∀ Δ : Derivation F K K, (fun q : OffDiag n => Δ (ψ (X q))) ∈ commutantPerp A := by
    intro Δ Y hY
    have h1 : offDiagMatrix (fun q : OffDiag n => Δ (ψ (X q))) = A.map Δ := by
      ext i j
      simp only [offDiagMatrix, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.map_apply]
      split_ifs with hij
      · rw [← genericMatrix_offDiag_apply d ⟨(i, j), hij⟩]
        rfl
      · obtain rfl := not_not.mp hij
        change 0 = Δ (ψ (genericMatrix d i i))
        rw [genericMatrix_diag_apply]
        exact ((congrArg Δ (ψ.commutes (d i))).trans (Δ.map_algebraMap (d i))).symm
    change (offDiagMatrix (fun q : OffDiag n => Δ (ψ (X q))) * Y).trace = 0
    rw [h1]
    exact trace_derivation_mul_eq_zero Δ A hA hY
  let ev : Derivation F K K →ₗ[K] commutantPerp A :=
    { toFun := fun Δ => ⟨_, hmem Δ⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro Δ hΔ
    have h0 : ∀ q, Δ (ψ (X q)) = 0 := fun q => congrFun (congrArg Subtype.val hΔ) q
    have h1 : ∀ f, Δ (ψ f) = 0 := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C a => exact (congrArg Δ (ψ.commutes a)).trans (Δ.map_algebraMap a)
      | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
      | mul_X f q hf => rw [map_mul, Δ.leibniz, hf, h0, smul_zero, smul_zero, add_zero]
    ext y
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := NilpotentCoordRing d) y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective s
    change Δ (ψ f / ψ g) = 0
    rw [Derivation.leibniz_div, h1, h1, smul_zero, smul_zero, sub_zero, smul_zero]
  exact (LinearMap.finrank_le_finrank_of_injective hev).trans (finrank_commutantPerp_le hn A hA).1

theorem algebraMap_residueField_apply {R : Type*} [CommRing R] [Algebra F R] (p : Ideal R)
    [p.IsPrime] (a : F) :
    algebraMap F p.ResidueField a = algebraMap R p.ResidueField (algebraMap F R a) :=
  IsScalarTower.algebraMap_apply F R p.ResidueField a

theorem universalMatrix_pow (d : Fin n → F) (m : ℕ) : universalMatrix d ^ m =
    (genericMatrix d ^ m).map (Ideal.Quotient.mk (nilpotentIdeal d)) :=
  (map_pow (Ideal.Quotient.mk (nilpotentIdeal d)).mapMatrix (genericMatrix d) m).symm

/-- For `n ≥ 2` and trace-zero `d`, where the `(n - 1)`-st power vanishes, the derivations of the
coordinate ring into the residue field realize a space of tangent vectors of dimension more than
`(n - 1)²`. -/
theorem exists_large_tangent (hn : 2 ≤ n) (d : Fin n → F) (hd : (∑ i : Fin n, d i) = 0)
    {κ : Type*} [Field κ] [Algebra F κ] [Algebra (NilpotentCoordRing d) κ]
    (hκ : ∀ a : F, algebraMap F κ a =
      algebraMap (NilpotentCoordRing d) κ (algebraMap F (NilpotentCoordRing d) a))
    (hpow : ∀ i j, algebraMap (NilpotentCoordRing d) κ ((universalMatrix d ^ (n - 1)) i j) = 0) :
    ∃ W : Submodule κ (OffDiag n → κ), (n - 1) ^ 2 < Module.finrank κ W ∧
      ∀ w ∈ W, ∃ D : Derivation F (NilpotentCoordRing d) κ,
        ∀ q, D (Ideal.Quotient.mk (nilpotentIdeal d) (X q)) = w q := by
  letI : Algebra (MvPolynomial (OffDiag n) F) κ :=
    ((algebraMap (NilpotentCoordRing d) κ).comp (Ideal.Quotient.mk (nilpotentIdeal d))).toAlgebra
  have h2 : IsScalarTower F (MvPolynomial (OffDiag n) F) κ := .of_algebraMap_eq hκ
  have hI : ∀ f ∈ nilpotentIdeal d, algebraMap (MvPolynomial (OffDiag n) F) κ f = 0 := by
    intro f hf
    change algebraMap (NilpotentCoordRing d) κ (Ideal.Quotient.mk (nilpotentIdeal d) f) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
  refine ⟨tangentAt κ d, lt_finrank_tangentAt hn d hd hI fun i j => ?_, fun w hw => ?_⟩
  · have h3 := hpow i j
    rw [universalMatrix_pow] at h3
    exact h3
  · obtain ⟨D, hD⟩ := exists_derivation_quotient (nilpotentIdeal d) (fun _ => rfl) (mkDerivation F w)
      (mkDerivation_eq_zero_of_mem_tangentAt d hI w hw)
    exact ⟨D, fun q => (hD (X q)).trans (mkDerivation_X F w q)⟩

/-- For `n ≥ 3` and trace-zero `d`, at a smooth point of `𝒩_d` the `(n - 1)`-st power of the
universal matrix does not vanish. -/
theorem exists_pow_notMem_of_smooth (hn : 3 ≤ n) (d : Fin n → F) (hd : (∑ i : Fin n, d i) = 0)
    (p : Ideal (NilpotentCoordRing d)) [p.IsPrime]
    (hp : Algebra.FormallySmooth F (Localization.AtPrime p)) :
    ∃ i j, (universalMatrix d ^ (n - 1)) i j ∉ p := by
  by_contra hcon
  push Not at hcon
  have := nilpotentCoordRing_isDomain hn d hd
  obtain ⟨W, h1, h2⟩ := exists_large_tangent (κ := p.ResidueField) (by omega) d hd
    (algebraMap_residueField_apply p) fun i j => Ideal.algebraMap_residueField_eq_zero.mpr (hcon i j)
  have h3 := finrank_le_finrank_derivation_of_smooth p hp _ W h2
  have h4 := finrank_derivation_functionField_le (by omega) d hd
    (FractionRing (NilpotentCoordRing d))
  omega

/-- The coordinate ring of a chart is smooth over `F`. -/
theorem chartRing_smooth (d : Fin n → F) (i : Fin n) : Algebra.Smooth F (ChartRing d i) := by
  have h1 : Algebra.Smooth F (MvPolynomial (OffRow n i) F) := ⟨inferInstance, inferInstance⟩
  have h2 : Algebra.Smooth (MvPolynomial (OffRow n i) F) (ChartRing d i) :=
    .of_isLocalization_Away (chartDet d i)
  exact .comp F (MvPolynomial (OffRow n i) F) (ChartRing d i)

/-- For trace-zero `d`, a point where the `(n - 1)`-st power of the universal matrix does not vanish
is smooth. -/
theorem mem_smoothLocus_of_pow_notMem (d : Fin n → F) (hd : (∑ i : Fin n, d i) = 0)
    (p : PrimeSpectrum (NilpotentCoordRing d)) (i j : Fin n)
    (h : (universalMatrix d ^ (n - 1)) j i ∉ p.asIdeal) :
    p ∈ Algebra.smoothLocus F (NilpotentCoordRing d) := by
  have hsm : Algebra.Smooth F (Localization.Away (chartFun d i)) :=
    have := chartRing_smooth d i
    .of_equiv (chartEquiv d i).symm
  have hfp : Algebra.FinitePresentation F (NilpotentCoordRing d) :=
    .quotient (IsNoetherian.noetherian _)
  refine Algebra.basicOpen_subset_smoothLocus_iff_smooth.mpr hsm ?_
  change chartFun d i ∉ p.asIdeal
  let κ := p.asIdeal.ResidueField
  let φ : MvPolynomial (OffDiag n) F →ₐ[F] κ :=
    (IsScalarTower.toAlgHom F (NilpotentCoordRing d) κ).comp
      (Ideal.Quotient.mkₐ F (nilpotentIdeal d))
  have hφ : ∀ f, φ f = 0 ↔ Ideal.Quotient.mk (nilpotentIdeal d) f ∈ p.asIdeal := fun f =>
    Ideal.algebraMap_residueField_eq_zero
  rw [universalMatrix_pow] at h
  intro hc
  refine cofactorDet_ne_zero_of_pow d hd φ (fun f hf => ?_) i j
    (fun h0 => h ((hφ _).mp h0)) ((hφ _).mpr hc)
  rw [hφ, Ideal.Quotient.eq_zero_iff_mem.mpr hf]
  exact p.asIdeal.zero_mem

/-- For `n ≥ 1` and trace-zero `d` some point of `𝒩_d` has a nonvanishing `(n - 1)`-st power. -/
theorem exists_point_pow_notMem (hn : 1 ≤ n) (d : Fin n → F) (hd : (∑ i : Fin n, d i) = 0) :
    ∃ (p : PrimeSpectrum (NilpotentCoordRing d)) (i j : Fin n),
      (universalMatrix d ^ (n - 1)) j i ∉ p.asIdeal := by
  obtain ⟨A, hA, hA', hAd⟩ := exists_regular_nilpotent_prescribed_diag hn d hd
  let φ : MvPolynomial (OffDiag n) F →ₐ[F] F := aeval (fun p : OffDiag n => A p.1.1 p.1.2)
  have hφ : ∀ f ∈ nilpotentIdeal d, φ f = 0 := (nilpotentIdeal_zeros d hd A hAd).mpr hA
  let χ : NilpotentCoordRing d →ₐ[F] F := Ideal.Quotient.liftₐ (nilpotentIdeal d) φ hφ
  have h1 : (universalMatrix d).map χ = A := genericMatrix_map_aeval d A hAd
  have h2 : (universalMatrix d ^ (n - 1)).map χ = A ^ (n - 1) :=
    (map_pow χ.toRingHom.mapMatrix (universalMatrix d) (n - 1)).trans
      (congrArg (· ^ (n - 1)) h1)
  have h3 : ∃ j i, (A ^ (n - 1)) j i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hA' (by ext j i; exact hcon j i)
  obtain ⟨j, i, hij⟩ := h3
  refine ⟨⟨RingHom.ker χ, RingHom.ker_isPrime χ⟩, i, j, fun h => hij ?_⟩
  rw [← h2, Matrix.map_apply]
  exact h

end Points

/-- **The smooth locus of `𝒩_d` for `n ≥ 3`** and trace-zero `d` is the nonempty open set where the
`(n - 1)`-st power of the universal matrix does not vanish. -/
theorem nilpotentCoordRing_smoothLocus {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n)
    (d : Fin n → F) (hd : (∑ i : Fin n, d i) = 0) :
    Algebra.smoothLocus F (NilpotentCoordRing d) =
        {p | ∃ i j, (universalMatrix d ^ (n - 1)) i j ∉ p.asIdeal} ∧
      (Algebra.smoothLocus F (NilpotentCoordRing d)).Nonempty := by
  constructor
  · ext p
    constructor
    · intro hp
      exact exists_pow_notMem_of_smooth hn d hd p.asIdeal hp
    · rintro ⟨j, i, h⟩
      exact mem_smoothLocus_of_pow_notMem d hd p i j h
  · obtain ⟨p, i, j, h⟩ := exists_point_pow_notMem (by omega) d hd
    exact ⟨p, mem_smoothLocus_of_pow_notMem d hd p i j h⟩

end NilpotentMatricesPrescribedDiagonalCount
