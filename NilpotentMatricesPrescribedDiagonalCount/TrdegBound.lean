/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.RingTheory.Smooth.Field
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Bounding the dimension of a prime by derivations

Let `p` be a prime of `F[x_i | i ∈ σ]` with `σ` finite and `F` perfect, and let `K` be the fraction
field of the quotient. The coheight of `p` is at most the transcendence degree of `K`, which is the
dimension of the space of `F`-derivations of `K`. A derivation is determined by its values on the
`x_i`, so any subspace of `K^σ` that contains all those value vectors bounds the coheight.
-/

@[expose] public section

set_option autoImplicit false

namespace NilpotentMatricesPrescribedDiagonalCount

open MvPolynomial TensorProduct

universe u v

/-- The Krull dimension of a ring integral over a subring is at most that of the subring. -/
theorem ringKrullDim_le_of_isIntegral {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : f.IsIntegral) : ringKrullDim B ≤ ringKrullDim A := by
  algebraize [f]
  have : Algebra.IsIntegral A B := ⟨hf⟩
  refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap f) ?_
  intro p q hpq
  have h : p.asIdeal < q.asIdeal := hpq
  exact Ideal.IsIntegral.under_lt_under (R := A) h

/-- The coheight of a prime is the dimension of its quotient ring. -/
theorem coheight_eq_ringKrullDim_quotient {A : Type u} [CommRing A] (p : PrimeSpectrum A) :
    (Order.coheight p : WithBot ℕ∞) = ringKrullDim (A ⧸ p.asIdeal) := by
  rw [Order.coheight_eq_krullDim_Ici, ringKrullDim_quotient]
  have : (PrimeSpectrum.zeroLocus (p.asIdeal : Set A)) = Set.Ici p := by
    ext q
    simp [PrimeSpectrum.mem_zeroLocus, ← PrimeSpectrum.asIdeal_le_asIdeal]
  rw [this]

section

variable {F : Type u} [Field F]

/-- A separable transcendence basis gives the dimension of the differentials. -/
theorem finrank_kaehler_of_transcendenceBasis {K : Type v} [Field K] [Algebra F K]
    {ι : Type v} [Fintype ι] {v : ι → K} (hb : AlgebraicIndependent F v)
    [Algebra.IsSeparable (IntermediateField.adjoin F (Set.range v)) K] :
    Module.finrank K (Ω[K⁄F]) = Fintype.card ι := by
  letI : Algebra (MvPolynomial ι F) K := (aeval v).toRingHom.toAlgebra
  have : IsScalarTower F (MvPolynomial ι F) K := .of_algebraMap_eq' (aeval v).comp_algebraMap.symm
  have h1 : Algebra.FormallyEtale (MvPolynomial ι F) K := by
    open scoped IntermediateField.algebraAdjoinAdjoin in
    letI : Algebra (MvPolynomial ι F) (Algebra.adjoin F (Set.range v)) :=
      hb.aevalEquiv.toRingEquiv.toRingHom.toAlgebra
    have : IsScalarTower (MvPolynomial ι F) (Algebra.adjoin F (Set.range v)) K :=
      .of_algebraMap_eq fun p => (hb.algebraMap_aevalEquiv p).symm
    have e1 : Algebra.FormallyEtale (MvPolynomial ι F) (Algebra.adjoin F (Set.range v)) :=
      Algebra.FormallyEtale.of_equiv (R := MvPolynomial ι F) (A := MvPolynomial ι F)
        (AlgEquiv.ofRingEquiv (f := hb.aevalEquiv.toRingEquiv) fun _ => rfl)
    have e2 : Algebra.FormallyEtale (Algebra.adjoin F (Set.range v))
        (IntermediateField.adjoin F (Set.range v)) := .of_isLocalization (nonZeroDivisors _)
    have e3 : Algebra.FormallyEtale (IntermediateField.adjoin F (Set.range v)) K :=
      .of_isSeparable _ K
    have e4 : Algebra.FormallyEtale (Algebra.adjoin F (Set.range v)) K :=
      .comp _ (IntermediateField.adjoin F (Set.range v)) _
    exact .comp _ (Algebra.adjoin F (Set.range v)) _
  let b := ((KaehlerDifferential.mvPolynomialBasis F ι).baseChange K).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale F (MvPolynomial ι F) K)
  exact Module.finrank_eq_card_basis b

/-- For a finitely generated field over a perfect field, the dimension of the space of
derivations is at least the number of any algebraically independent family. -/
theorem card_le_finrank_derivation [PerfectField F] {K : Type v} [Field K] [Algebra F K]
    [Algebra.EssFiniteType F K] {s : ℕ} {x : Fin s → K} (hx : AlgebraicIndependent F x) :
    Module.Finite K (Derivation F K K) ∧ s ≤ Module.finrank K (Derivation F K K) := by
  obtain ⟨t, ht, H⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField F K
  have : Algebra.IsSeparable
      (↥(IntermediateField.adjoin F (Set.range ((↑) : t → K)))) K := by
    convert! H <;> simp
  have h1 := finrank_kaehler_of_transcendenceBasis (v := ((↑) : t → K)) ht.1
  have e := KaehlerDifferential.linearMapEquivDerivation (M := K) F K
  have h2 : Module.finrank K (Derivation F K K) = Fintype.card t := by
    rw [← e.finrank_eq, ← h1]
    exact Subspace.dual_finrank_eq
  refine ⟨Module.Finite.equiv e, ?_⟩
  rw [h2]
  have h3 := hx.lift_cardinalMk_le_trdeg
  have h4 := ht.lift_cardinalMk_eq_trdeg
  rw [Cardinal.lift_id, Cardinal.lift_id] at h4
  rw [← h4] at h3
  simpa using h3

/-- If every vector of values of a derivation lies in the subspace `W`, then the coheight of
the prime is at most the dimension of `W`. -/
theorem coheight_le_finrank_of_derivation [PerfectField F] {σ : Type v} [Fintype σ]
    (p : PrimeSpectrum (MvPolynomial σ F))
    (W : Submodule (FractionRing (MvPolynomial σ F ⧸ p.asIdeal))
      (σ → FractionRing (MvPolynomial σ F ⧸ p.asIdeal)))
    (hW : ∀ Δ : Derivation F (FractionRing (MvPolynomial σ F ⧸ p.asIdeal))
        (FractionRing (MvPolynomial σ F ⧸ p.asIdeal)),
      (fun i => Δ (algebraMap (MvPolynomial σ F ⧸ p.asIdeal) _
        (Ideal.Quotient.mk p.asIdeal (X i)))) ∈ W) :
    Order.coheight p ≤
      (Module.finrank (FractionRing (MvPolynomial σ F ⧸ p.asIdeal)) W : ℕ∞) := by
  set A := MvPolynomial σ F ⧸ p.asIdeal
  set K := FractionRing A
  obtain ⟨s, g, hg, hint⟩ := exists_integral_inj_algHom_of_fg F A
  have hdim : Order.coheight p ≤ (s : ℕ∞) := by
    have h1 := ringKrullDim_le_of_isIntegral g.toRingHom hint
    rw [← coheight_eq_ringKrullDim_quotient,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_fin] at h1
    exact_mod_cast h1
  have : Algebra.EssFiniteType A K := .of_isLocalization _ (nonZeroDivisors A)
  have : Algebra.EssFiniteType F K := .comp F A K
  have hx : AlgebraicIndependent F fun i : Fin s => algebraMap A K (g (X i)) := by
    rw [algebraicIndependent_iff_injective_aeval]
    have : (aeval fun i : Fin s => algebraMap A K (g (X i))) =
        (IsScalarTower.toAlgHom F A K).comp g := by
      ext i; simp
    rw [this]
    exact (IsFractionRing.injective A K).comp hg
  obtain ⟨hfin, hle⟩ := card_le_finrank_derivation hx
  let ev : Derivation F K K →ₗ[K] W :=
    { toFun := fun Δ => ⟨_, hW Δ⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro Δ hΔ
    have h0 : ∀ i, Δ (algebraMap A K (Ideal.Quotient.mk p.asIdeal (X i))) = 0 := fun i =>
      congrFun (congrArg Subtype.val hΔ) i
    have h1 : ∀ a : A, Δ (algebraMap A K a) = 0 := by
      intro a
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
      induction q using MvPolynomial.induction_on with
      | C a =>
        have : algebraMap A K (Ideal.Quotient.mk p.asIdeal (C a)) = algebraMap F K a := by
          rw [IsScalarTower.algebraMap_apply F A K]; rfl
        rw [this]; exact Δ.map_algebraMap a
      | add a b ha hb => simp only [map_add, ha, hb, add_zero]
      | mul_X a i ha => simp only [map_mul, Derivation.leibniz, ha, h0, smul_zero, add_zero]
    ext z
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    rw [Derivation.leibniz_div, h1, h1]
    simp
  have := LinearMap.finrank_le_finrank_of_injective hev
  exact hdim.trans (by exact_mod_cast hle.trans this)

end

end NilpotentMatricesPrescribedDiagonalCount
