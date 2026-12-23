/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NilpotentMatricesPrescribedDiagonalCount.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Fine–Herstein Nilpotent Count (L1), Trace Vanishing, and `n = 2` Sharpness

Pure-kernel Lean 4 proofs (`0 sorry`, `0 native_decide`, standard 3 axioms):
- `matrix_isNilpotent_iff_pow_eq_zero`: `IsNilpotent A ↔ A ^ m = 0` for `A : Matrix (Fin m) (Fin m) K`
- `nilpotent_trace_eq_zero`: `A ^ m = 0 → Matrix.trace A = 0`
- `fine_herstein_count` (L1): `nilpotentCount K m = (Fintype.card K) ^ (m * m - m)`
- `nilpotent_2x2_iff`: exact `2 × 2` nilpotency criterion when `A 0 0 + A 1 1 = 0`
-/

@[expose] public section

set_option autoImplicit false

namespace NilpotentMatricesPrescribedDiagonalCount

open Polynomial

/-! ### Basic Nilpotency Equivalences -/

/-- A square `m × m` matrix over a field is nilpotent iff its `m`-th power vanishes. -/
theorem matrix_isNilpotent_iff_pow_eq_zero {K : Type*} [Field K] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) K) : IsNilpotent A ↔ A ^ m = 0 := by
  constructor
  · intro hA
    have hsub : A.charpoly - X ^ m = 0 := by
      have h1 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA
      rw [Fintype.card_fin] at h1
      exact h1.eq_zero
    have hcp : A.charpoly = X ^ m := sub_eq_zero.mp hsub
    have haeval := Matrix.aeval_self_charpoly A
    rw [hcp, map_pow, aeval_X] at haeval
    exact haeval
  · intro hA
    exact ⟨m, hA⟩

/-- Every nilpotent matrix over a field has trace zero. -/
theorem nilpotent_trace_eq_zero {K : Type*} [Field K] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) K} (hA : A ^ m = 0) : Matrix.trace A = 0 :=
  (Matrix.isNilpotent_trace_of_isNilpotent ⟨m, hA⟩).eq_zero

/-- Fiberwise counting in `Nat.card` over any finite target type. -/
private lemma natCard_eq_sum_fiber {α β : Type*} [Finite α] [Fintype β] (f : α → β) :
    Nat.card α = ∑ y : β, Nat.card {x : α // f x = y} := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card]
  have h1 : Fintype.card α = ∑ y : β, (Finset.univ.filter fun x : α => f x = y).card := by
    rw [← Finset.card_univ]
    simpa [Finset.sum_const, smul_eq_mul, mul_one] using
      (Finset.sum_fiberwise (Finset.univ : Finset α) f (fun _ => (1 : ℕ))).symm
  rw [h1]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma natCard_eq_fintype_card' {α : Type*} {inst : Fintype α} :
    Nat.card α = @Fintype.card α inst :=
  @Nat.card_eq_fintype_card α inst

/-- The number of nilpotent endomorphisms of a `j`-dimensional `K`-space equals `nilpotentCount K j`. -/
lemma card_isNilpotent_end_eq {K : Type*} [Field K] [Fintype K]
    {V : Type*} [AddCommGroup V] [Module K V] [Fintype V]
    {j : ℕ} (hj : Module.finrank K V = j) :
    Nat.card {f : Module.End K V // IsNilpotent f} = nilpotentCount K j := by
  have eV : V ≃ₗ[K] (Fin j → K) :=
    LinearEquiv.ofFinrankEq V (Fin j → K) (by rw [hj, Module.finrank_fin_fun])
  let eAlg : Module.End K V ≃ₐ[K] Matrix (Fin j) (Fin j) K :=
    (eV.conjAlgEquiv K).trans (LinearMap.toMatrixAlgEquiv (Pi.basisFun K (Fin j)))
  have eNil : {f : Module.End K V // IsNilpotent f} ≃
      {A : Matrix (Fin j) (Fin j) K // A ^ j = 0} :=
    { toFun := fun ⟨f, hf⟩ => ⟨eAlg f, (matrix_isNilpotent_iff_pow_eq_zero _).mp (hf.map eAlg)⟩
      invFun := fun ⟨A, hA⟩ =>
        ⟨eAlg.symm A, ((matrix_isNilpotent_iff_pow_eq_zero A).mpr hA).map eAlg.symm⟩
      left_inv := fun ⟨f, _⟩ => Subtype.ext (eAlg.symm_apply_apply f)
      right_inv := fun ⟨A, _⟩ => Subtype.ext (eAlg.apply_symm_apply A) }
  unfold nilpotentCount
  rw [Nat.card_congr eNil]
  exact natCard_eq_fintype_card'

/-- The number of linear automorphisms of a `j`-dimensional `K`-space equals `|GL (Fin j) K|`. -/
lemma card_linearEquiv_eq_card_GL {K : Type*} [Field K] [Fintype K]
    {V : Type*} [AddCommGroup V] [Module K V] [Fintype V]
    {j : ℕ} (hj : Module.finrank K V = j) :
    Nat.card (V ≃ₗ[K] V) = Nat.card (GL (Fin j) K) := by
  have eV : V ≃ₗ[K] (Fin j → K) :=
    LinearEquiv.ofFinrankEq V (Fin j → K) (by rw [hj, Module.finrank_fin_fun])
  let eAlg : Module.End K V ≃ₐ[K] Matrix (Fin j) (Fin j) K :=
    (eV.conjAlgEquiv K).trans (LinearMap.toMatrixAlgEquiv (Pi.basisFun K (Fin j)))
  let eGL : (V ≃ₗ[K] V) ≃ GL (Fin j) K :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K V).symm.trans
      (Units.mapEquiv eAlg.toMulEquiv)
  exact Nat.card_congr eGL

/-! ### Lemma L1: Fine–Herstein via Fitting Decomposition -/

/-- Recursive ratio `|GL_{m+1}(K)| = |GL_m(K)| * q^m * (q^(m+1) - 1)`. -/
lemma card_GL_succ (K : Type*) [Field K] [Fintype K] (m : ℕ) :
    Nat.card (GL (Fin (m + 1)) K) =
      Nat.card (GL (Fin m) K) * (Fintype.card K) ^ m *
        ((Fintype.card K) ^ (m + 1) - 1) := by
  have h1 : Nat.card (GL (Fin (m + 1)) K) =
      ∏ i : Fin (m + 1), ((Fintype.card K) ^ (m + 1) - (Fintype.card K) ^ i.1) := by
    simpa [Nat.card_eq_fintype_card] using (Matrix.card_GL_field (𝔽 := K) (n := m + 1))
  have h0 : Nat.card (GL (Fin m) K) =
      ∏ i : Fin m, ((Fintype.card K) ^ m - (Fintype.card K) ^ i.1) := by
    simpa [Nat.card_eq_fintype_card] using (Matrix.card_GL_field (𝔽 := K) (n := m))
  rw [h1, h0, Fin.prod_univ_succ]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ]
  have hfactor : ∀ i : Fin m,
      (Fintype.card K) ^ (m + 1) - (Fintype.card K) ^ (i.1 + 1) =
        (Fintype.card K) * ((Fintype.card K) ^ m - (Fintype.card K) ^ i.1) := by
    intro i
    rw [pow_succ', pow_succ', Nat.mul_sub_left_distrib]
  simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- `|GL_m(K)| > 0` for every finite field `K` and `m : ℕ`. -/
lemma card_GL_pos (K : Type*) [Field K] [Fintype K] (m : ℕ) :
    0 < Nat.card (GL (Fin m) K) := by
  have : Finite (GL (Fin m) K) := Finite.of_injective Units.val Units.val_injective
  exact Nat.card_pos_iff.mpr ⟨⟨1⟩, inferInstance⟩

/-- Counting complementary subspace pairs `(U, W)` with `finrank U = j` via fiberwise decomposition
of `((Fin m → K) ≃ₗ[K] (Fin m → K))` (avoiding dependent `HEq`). -/
lemma card_isCompl_mul_card_GL (K : Type*) [Field K] [Fintype K] (m j : ℕ) (hjm : j ≤ m) :
    Nat.card {p : Submodule K (Fin m → K) × Submodule K (Fin m → K) //
        IsCompl p.1 p.2 ∧ Module.finrank K p.1 = j} *
      Nat.card (GL (Fin j) K) * Nat.card (GL (Fin (m - j)) K) =
      Nat.card (GL (Fin m) K) := by
  classical
  have : Finite (Submodule K (Fin m → K)) :=
    Finite.of_injective (SetLike.coe : Submodule K (Fin m → K) → Set (Fin m → K))
      SetLike.coe_injective
  have : Finite ((Fin m → K) ≃ₗ[K] (Fin m → K)) :=
    Finite.of_injective (fun e : (Fin m → K) ≃ₗ[K] (Fin m → K) => (e : (Fin m → K) → (Fin m → K)))
      (fun _ _ h => LinearEquiv.ext (congrFun h))
  let eSplit : Fin j ⊕ Fin (m - j) ≃ Fin m :=
    (finSumFinEquiv).trans (finCongr (Nat.add_sub_cancel' hjm))
  let eCoord : (Fin m → K) ≃ₗ[K] ((Fin j → K) × (Fin (m - j) → K)) :=
    (LinearEquiv.funCongrLeft K K eSplit).trans (LinearEquiv.sumArrowLequivProdArrow _ _ K K)
  let S := {p : Submodule K (Fin m → K) × Submodule K (Fin m → K) //
      IsCompl p.1 p.2 ∧ Module.finrank K p.1 = j}
  have : Fintype S := Fintype.ofFinite S
  -- Forward map sending L ∈ Aut(K^m) to the pair of complementary spans of its first j and last m-j axes
  let splitMap : ((Fin m → K) ≃ₗ[K] (Fin m → K)) → S := fun L =>
    let eL := eCoord.symm.trans L
    let U := LinearMap.range (eL.toLinearMap.comp (LinearMap.inl K (Fin j → K) (Fin (m - j) → K)))
    let W := LinearMap.range (eL.toLinearMap.comp (LinearMap.inr K (Fin j → K) (Fin (m - j) → K)))
    have hUW : IsCompl U W := by
      constructor
      · rw [Submodule.disjoint_def]
        rintro x ⟨u, rfl⟩ ⟨w, hw⟩
        have hinj := eL.injective hw
        have hu0 : u = 0 := by simpa using congrArg Prod.fst hinj.symm
        simp [hu0]
      · rw [codisjoint_iff, eq_top_iff]
        intro x _
        obtain ⟨⟨u, w⟩, hx⟩ := eL.surjective x
        rw [← hx, Submodule.mem_sup]
        refine ⟨eL (u, 0), ⟨u, rfl⟩, eL (0, w), ⟨w, rfl⟩, ?_⟩
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    have hinjU : Function.Injective
        (eL.toLinearMap.comp (LinearMap.inl K (Fin j → K) (Fin (m - j) → K))) :=
      eL.injective.comp LinearMap.inl_injective
    have hdimU : Module.finrank K U = j := by
      rw [← (LinearEquiv.ofInjective _ hinjU).finrank_eq, Module.finrank_fin_fun]
    ⟨(U, W), hUW, hdimU⟩
  -- For any fixed p = (U, W) : S, the fiber {L // splitMap L = p} is equivalent to
  -- Iso_K(K^j, U) × Iso_K(K^(m-j), W)
  have hfiber_card : ∀ p : S,
      Nat.card {L : (Fin m → K) ≃ₗ[K] (Fin m → K) // splitMap L = p} =
        Nat.card (GL (Fin j) K) * Nat.card (GL (Fin (m - j)) K) := by
    intro ⟨⟨U, W⟩, hUW, hdimU⟩
    let fibEquiv : {L : (Fin m → K) ≃ₗ[K] (Fin m → K) // splitMap L = ⟨(U, W), hUW, hdimU⟩} ≃
        (((Fin j → K) ≃ₗ[K] U) × ((Fin (m - j) → K) ≃ₗ[K] W)) :=
      { toFun := fun ⟨L, hL⟩ =>
          let eL := eCoord.symm.trans L
          have hU_eq : LinearMap.range
              (eL.toLinearMap.comp (LinearMap.inl K (Fin j → K) (Fin (m - j) → K))) = U :=
            congrArg (fun x : S => x.1.1) hL
          have hW_eq : LinearMap.range
              (eL.toLinearMap.comp (LinearMap.inr K (Fin j → K) (Fin (m - j) → K))) = W :=
            congrArg (fun x : S => x.1.2) hL
          have hinjU : Function.Injective
              (eL.toLinearMap.comp (LinearMap.inl K (Fin j → K) (Fin (m - j) → K))) :=
            eL.injective.comp LinearMap.inl_injective
          have hinjW : Function.Injective
              (eL.toLinearMap.comp (LinearMap.inr K (Fin j → K) (Fin (m - j) → K))) :=
            eL.injective.comp LinearMap.inr_injective
          ((LinearEquiv.ofInjective _ hinjU).trans (LinearEquiv.ofEq _ _ hU_eq),
           (LinearEquiv.ofInjective _ hinjW).trans (LinearEquiv.ofEq _ _ hW_eq))
        invFun := fun ⟨eU, eW⟩ =>
          let L := eCoord.trans ((eU.prodCongr eW).trans (Submodule.prodEquivOfIsCompl U W hUW))
          have hL : splitMap L = ⟨(U, W), hUW, hdimU⟩ := by
            apply Subtype.ext
            apply Prod.ext
            · ext x
              simp only [splitMap, L, LinearMap.mem_range, LinearMap.comp_apply, LinearMap.inl_apply,
                LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
                LinearEquiv.prodCongr_apply, map_zero,
                Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, add_zero]
              exact ⟨fun ⟨u, hu⟩ => hu ▸ (eU u).2, fun hx => ⟨eU.symm ⟨x, hx⟩, by simp⟩⟩
            · ext x
              simp only [splitMap, L, LinearMap.mem_range, LinearMap.comp_apply, LinearMap.inr_apply,
                LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
                LinearEquiv.prodCongr_apply, map_zero,
                Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, zero_add]
              exact ⟨fun ⟨w, hw⟩ => hw ▸ (eW w).2, fun hx => ⟨eW.symm ⟨x, hx⟩, by simp⟩⟩
          ⟨L, hL⟩
        left_inv := by
          rintro ⟨L, hL⟩
          apply Subtype.ext
          apply LinearEquiv.ext
          intro v
          simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
            Submodule.coe_prodEquivOfIsCompl', LinearEquiv.coe_ofEq_apply,
            LinearEquiv.ofInjective_apply, LinearMap.comp_apply, LinearMap.inl_apply,
            LinearMap.inr_apply, LinearEquiv.coe_coe]
          rw [← map_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta,
            LinearEquiv.symm_apply_apply]
        right_inv := by
          rintro ⟨eU, eW⟩
          apply Prod.ext
          · apply LinearEquiv.ext
            intro u
            apply Subtype.ext
            simp only [LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
              LinearEquiv.ofInjective_apply, LinearMap.comp_apply, LinearMap.inl_apply,
              LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearEquiv.prodCongr_apply,
              map_zero, Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, add_zero]
          · apply LinearEquiv.ext
            intro w
            apply Subtype.ext
            simp only [LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
              LinearEquiv.ofInjective_apply, LinearMap.comp_apply, LinearMap.inr_apply,
              LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearEquiv.prodCongr_apply,
              map_zero, Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, zero_add] }
    rw [Nat.card_congr fibEquiv, Nat.card_prod]
    have hdimU' : Module.finrank K U = j := hdimU
    have hdimW : Module.finrank K W = m - j := by
      have htot : Module.finrank K U + Module.finrank K W = m := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_add_eq_of_isCompl hUW
      rw [hdimU'] at htot
      omega
    have eU0 : (Fin j → K) ≃ₗ[K] U :=
      LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hdimU'])
    have eW0 : (Fin (m - j) → K) ≃ₗ[K] W :=
      LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hdimW])
    have cU : Nat.card ((Fin j → K) ≃ₗ[K] U) = Nat.card (GL (Fin j) K) := by
      rw [← card_linearEquiv_eq_card_GL (V := U) hdimU']
      exact Nat.card_congr
        { toFun := fun e => eU0.symm.trans e
          invFun := fun e => eU0.trans e
          left_inv := fun e => by ext x; simp
          right_inv := fun e => by ext x; simp }
    have cW : Nat.card ((Fin (m - j) → K) ≃ₗ[K] W) = Nat.card (GL (Fin (m - j)) K) := by
      rw [← card_linearEquiv_eq_card_GL (V := W) hdimW]
      exact Nat.card_congr
        { toFun := fun e => eW0.symm.trans e
          invFun := fun e => eW0.trans e
          left_inv := fun e => by ext x; simp
          right_inv := fun e => by ext x; simp }
    rw [cU, cW]
  have hsum := natCard_eq_sum_fiber splitMap
  simp_rw [hfiber_card, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card] at hsum
  rw [card_linearEquiv_eq_card_GL (V := Fin m → K) (Module.finrank_fin_fun K)] at hsum
  dsimp only [S] at hsum
  rw [← mul_assoc] at hsum
  exact hsum.symm

/-- Helper: powers of a `prodMap` conjugated by `Submodule.prodEquivOfIsCompl`. -/
lemma conj_prodMap_pow {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {U W : Submodule K V} (hUW : IsCompl U W) (f : Module.End K U) (g : Module.End K W) (k : ℕ) :
    ((Submodule.prodEquivOfIsCompl U W hUW).conj (f.prodMap g)) ^ k =
      (Submodule.prodEquivOfIsCompl U W hUW).conj ((f ^ k).prodMap (g ^ k)) := by
  induction k with
  | zero =>
    ext v
    simp only [pow_zero, LinearEquiv.conj_apply, Module.End.one_eq_id, LinearMap.id_apply]
    change v = (Submodule.prodEquivOfIsCompl U W hUW)
      (((LinearMap.id : Module.End K U).prodMap (LinearMap.id : Module.End K W))
        ((Submodule.prodEquivOfIsCompl U W hUW).symm v))
    simp only [LinearMap.prodMap_apply, LinearMap.id_apply, Prod.mk.eta,
      LinearEquiv.apply_symm_apply]
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ, ih]
    ext v
    simp only [Module.End.mul_apply, LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rfl

/-- **(L1) Fine–Herstein count:** `|N_m(F_q)| = q^(m^2 - m)` for all `m ≥ 0`. -/
theorem fine_herstein_count (K : Type*) [Field K] [Fintype K] (m : ℕ) :
    nilpotentCount K m = (Fintype.card K) ^ (m * m - m) := by
  classical
  have hfit : ∀ r : ℕ,
      ∑ j ∈ Finset.range (r + 1),
        (nilpotentCount K j : ℚ) / (Nat.card (GL (Fin j) K) : ℚ) =
        ((Fintype.card K : ℚ) ^ (r * r)) / (Nat.card (GL (Fin r) K) : ℚ) := by
    intro r
    let V := Fin r → K
    have : Finite (Submodule K V) :=
      Finite.of_injective (SetLike.coe : Submodule K V → Set V) SetLike.coe_injective
    have : Finite (Module.End K V) :=
      Finite.of_injective (fun φ : Module.End K V => (φ : V → V))
        (fun _ _ h => LinearMap.ext (congrFun h))
    let PairType := {p : Submodule K V × Submodule K V // IsCompl p.1 p.2}
    have : Fintype PairType := Fintype.ofFinite PairType
    let fittingMap : Module.End K V → PairType := fun φ =>
      ⟨(⨆ k : ℕ, LinearMap.ker (φ ^ k), ⨅ k : ℕ, LinearMap.range (φ ^ k)),
        LinearMap.isCompl_iSup_ker_pow_iInf_range_pow φ⟩
    -- For each fixed complementary pair p = (U, W), the fiber of fittingMap is
    -- equivalent to {f : End K U // IsNilpotent f} × (W ≃ₗ[K] W).
    have hfiber_card : ∀ p : PairType,
        Nat.card {φ : Module.End K V // fittingMap φ = p} =
          Nat.card ({f : Module.End K p.1.1 // IsNilpotent f} × (p.1.2 ≃ₗ[K] p.1.2)) := by
      intro ⟨⟨U, W⟩, hUW⟩
      let eFib : {φ : Module.End K V // fittingMap φ = ⟨(U, W), hUW⟩} ≃
          ({f : Module.End K U // IsNilpotent f} × (W ≃ₗ[K] W)) :=
        { toFun := fun ⟨φ, hφ⟩ =>
            have hU : ⨆ k : ℕ, LinearMap.ker (φ ^ k) = U := congrArg (fun x : PairType => x.1.1) hφ
            have hW : ⨅ k : ℕ, LinearMap.range (φ ^ k) = W := congrArg (fun x : PairType => x.1.2) hφ
            have hker_mono : ∀ {a b : ℕ}, a ≤ b → LinearMap.ker (φ ^ a) ≤ LinearMap.ker (φ ^ b) := by
              intro a b hle x hx
              rw [LinearMap.mem_ker] at hx ⊢
              rw [← Nat.sub_add_cancel hle, pow_add, Module.End.mul_apply, hx, map_zero]
            have hdir : Directed (· ≤ ·) (fun k : ℕ => LinearMap.ker (φ ^ k)) := fun i j =>
              ⟨max i j, hker_mono (le_max_left i j), hker_mono (le_max_right i j)⟩
            have hφU : ∀ x ∈ U, φ x ∈ U := by
              intro x hx
              rw [← hU] at hx ⊢
              rw [Submodule.mem_iSup_of_directed (fun k : ℕ => LinearMap.ker (φ ^ k)) hdir] at hx ⊢
              rcases hx with ⟨k, hk⟩
              refine ⟨k, ?_⟩
              rw [LinearMap.mem_ker] at hk ⊢
              rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, hk, map_zero]
            have hφW : ∀ x ∈ W, φ x ∈ W := by
              intro x hx
              rw [← hW] at hx ⊢
              rw [Submodule.mem_iInf] at hx ⊢
              intro k
              obtain ⟨y, hy⟩ := hx k
              exact ⟨φ y, by rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, hy]⟩
            let f : Module.End K U := φ.restrict hφU
            have hf : IsNilpotent f := by
              rw [LinearMap.isNilpotent_iff_charpoly, LinearMap.charpoly_eq_X_pow_iff]
              intro ⟨x, hx⟩
              rw [← hU] at hx
              rw [Submodule.mem_iSup_of_directed (fun k : ℕ => LinearMap.ker (φ ^ k)) hdir] at hx
              rcases hx with ⟨k, hk⟩
              refine ⟨k, Subtype.ext ?_⟩
              have hpow : ∀ n (y : U), ((f ^ n) y : V) = (φ ^ n) (y : V) := by
                intro n
                induction n with
                | zero => intro y; rfl
                | succ n ih =>
                  intro y
                  rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
                  exact congrArg φ (ih y)
              rw [hpow, LinearMap.mem_ker.mp hk]
              rfl
            let gLin : Module.End K W := φ.restrict hφW
            have hginj : Function.Injective gLin := by
              rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
              intro ⟨w, hw⟩ hker
              have hφw : φ w = 0 := congrArg Subtype.val hker
              have hwU : w ∈ U := by
                rw [← hU]
                exact Submodule.mem_iSup_of_mem 1 (by simpa [LinearMap.mem_ker] using hφw)
              exact Subtype.ext (Submodule.disjoint_def.mp hUW.disjoint w hwU hw)
            ⟨⟨f, hf⟩, LinearEquiv.ofInjectiveEndo gLin hginj⟩
          invFun := fun ⟨⟨f, hf⟩, g⟩ =>
            let e := Submodule.prodEquivOfIsCompl U W hUW
            let φ := e.conj (f.prodMap g.toLinearMap)
            have hφ_eq : fittingMap φ = ⟨(U, W), hUW⟩ := by
              obtain ⟨N, hN⟩ := hf
              apply Subtype.ext
              apply Prod.ext
              · -- ⨆ k, ker (φ^k) = U
                have hgk_inj : ∀ n : ℕ, Function.Injective (g.toLinearMap ^ n) := by
                  intro n
                  induction n with
                  | zero => exact Function.injective_id
                  | succ n ih =>
                    rw [pow_succ, Module.End.mul_eq_comp, LinearMap.coe_comp]
                    exact Function.Injective.comp ih
                      (show Function.Injective g.toLinearMap from g.injective)
                apply le_antisymm
                · rw [iSup_le_iff]
                  intro k x hx
                  rw [LinearMap.mem_ker, conj_prodMap_pow] at hx
                  have h0 : ((f ^ k).prodMap (g.toLinearMap ^ k)) (e.symm x) = 0 := by
                    apply e.injective
                    rw [map_zero]
                    exact hx
                  rcases heq : e.symm x with ⟨u, w⟩
                  rw [heq] at h0
                  have hw0 : (g.toLinearMap ^ k) w = 0 := congrArg Prod.snd h0
                  have hw : w = 0 := hgk_inj k (by rw [hw0, map_zero])
                  have hx_eq : x = e (u, 0) := by
                    rw [← hw, ← heq, e.apply_symm_apply]
                  rw [hx_eq]
                  exact show (u : V) + 0 ∈ U by rw [add_zero]; exact u.2
                · refine le_trans ?_ (le_iSup (fun k : ℕ => LinearMap.ker (φ ^ k)) N)
                  intro u hu
                  rw [LinearMap.mem_ker, conj_prodMap_pow]
                  have heu : e.symm u = (⟨u, hu⟩, 0) := by
                    apply e.injective
                    rw [e.apply_symm_apply]
                    change u = (u : V) + 0
                    rw [add_zero]
                  change e (((f ^ N).prodMap (g.toLinearMap ^ N)) (e.symm u)) = 0
                  rw [heu, LinearMap.prodMap_apply, hN, LinearMap.zero_apply, map_zero]
                  exact map_zero e
              · -- ⨅ k, range (φ^k) = W
                apply le_antisymm
                · refine le_trans (iInf_le (fun k : ℕ => LinearMap.range (φ ^ k)) N) ?_
                  rintro x ⟨y, rfl⟩
                  rw [conj_prodMap_pow]
                  rcases heq : e.symm y with ⟨u, w⟩
                  change e (((f ^ N).prodMap (g.toLinearMap ^ N)) (e.symm y)) ∈ W
                  rw [heq, LinearMap.prodMap_apply, hN, LinearMap.zero_apply]
                  change (0 : V) + ((g.toLinearMap ^ N) w : V) ∈ W
                  rw [zero_add]
                  exact ((g.toLinearMap ^ N) w).2
                · rw [le_iInf_iff]
                  intro k w hw
                  have hgk_surj : Function.Surjective (g.toLinearMap ^ k) := by
                    induction k with
                    | zero => exact Function.surjective_id
                    | succ k ih =>
                      rw [pow_succ, Module.End.mul_eq_comp, LinearMap.coe_comp]
                      exact ih.comp g.surjective
                  obtain ⟨w0, hw0⟩ := hgk_surj ⟨w, hw⟩
                  refine ⟨(w0 : V), ?_⟩
                  rw [conj_prodMap_pow]
                  have hew : e.symm (w0 : V) = (0, w0) := by
                    apply e.injective
                    rw [e.apply_symm_apply]
                    change (w0 : V) = 0 + (w0 : V)
                    rw [zero_add]
                  change e (((f ^ k).prodMap (g.toLinearMap ^ k)) (e.symm (w0 : V))) = w
                  rw [hew, LinearMap.prodMap_apply, map_zero, hw0]
                  change (0 : V) + w = w
                  rw [zero_add]
            ⟨φ, hφ_eq⟩
          left_inv := by
            rintro ⟨φ, hφ⟩
            apply Subtype.ext
            apply LinearMap.ext
            intro v
            let e := Submodule.prodEquivOfIsCompl U W hUW
            rcases hev : e.symm v with ⟨u, w⟩
            have hv : v = (u : V) + (w : V) := by
              have h1 := congrArg e hev
              rw [e.apply_symm_apply] at h1
              exact h1
            change e (((φ.restrict _) |>.prodMap
              (LinearEquiv.ofInjectiveEndo (φ.restrict _) _).toLinearMap) (e.symm v)) = φ v
            rw [hev, LinearMap.prodMap_apply]
            change (φ (u : V)) + (φ (w : V)) = φ v
            rw [hv, map_add]
          right_inv := by
            rintro ⟨⟨f, hf⟩, g⟩
            apply Prod.ext
            · apply Subtype.ext
              apply LinearMap.ext
              rintro ⟨u, hu⟩
              apply Subtype.ext
              let e := Submodule.prodEquivOfIsCompl U W hUW
              have heu : e.symm u = (⟨u, hu⟩, 0) := by
                apply e.injective
                rw [e.apply_symm_apply]
                change u = u + 0
                rw [add_zero]
              change e ((f.prodMap g.toLinearMap) (e.symm u)) = (f ⟨u, hu⟩ : V)
              rw [heu, LinearMap.prodMap_apply, map_zero]
              change (f ⟨u, hu⟩ : V) + 0 = (f ⟨u, hu⟩ : V)
              rw [add_zero]
            · apply LinearEquiv.ext
              rintro ⟨w, hw⟩
              apply Subtype.ext
              let e := Submodule.prodEquivOfIsCompl U W hUW
              have hew : e.symm w = (0, ⟨w, hw⟩) := by
                apply e.injective
                rw [e.apply_symm_apply]
                change w = 0 + w
                rw [zero_add]
              change e ((f.prodMap g.toLinearMap) (e.symm w)) = (g ⟨w, hw⟩ : V)
              rw [hew, LinearMap.prodMap_apply, map_zero]
              change (0 : V) + (g ⟨w, hw⟩ : V) = (g ⟨w, hw⟩ : V)
              rw [zero_add] }
      exact Nat.card_congr eFib
    have hcardM : Nat.card (Module.End K V) = (Fintype.card K) ^ (r * r) := by
      have e : Module.End K V ≃ Matrix (Fin r) (Fin r) K :=
        (LinearMap.toMatrixAlgEquiv (Pi.basisFun K (Fin r))).toEquiv
      rw [Nat.card_congr e, Matrix.card_matrix, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    have hcardFit : (Fintype.card K) ^ (r * r) =
        ∑ p : PairType,
          Nat.card ({f : Module.End K p.1.1 // IsNilpotent f} × (p.1.2 ≃ₗ[K] p.1.2)) := by
      rw [← hcardM, natCard_eq_sum_fiber fittingMap]
      apply Finset.sum_congr rfl
      intro p _
      exact hfiber_card p
    have hgroup : (∑ p : PairType,
        Nat.card ({f : Module.End K p.1.1 // IsNilpotent f} × (p.1.2 ≃ₗ[K] p.1.2))) =
        ∑ j ∈ Finset.range (r + 1),
          Nat.card {p : Submodule K V × Submodule K V //
            IsCompl p.1 p.2 ∧ Module.finrank K p.1 = j} *
            (nilpotentCount K j * Nat.card (GL (Fin (r - j)) K)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : PairType => Module.finrank K p.1.1)
        (t := Finset.range (r + 1))]
      · apply Finset.sum_congr rfl
        intro j _
        have hdim_eq : ∀ p : PairType, Module.finrank K p.1.1 = j →
            Nat.card ({f : Module.End K p.1.1 // IsNilpotent f} × (p.1.2 ≃ₗ[K] p.1.2)) =
              nilpotentCount K j * Nat.card (GL (Fin (r - j)) K) := by
          intro p hp
          have hW : Module.finrank K p.1.2 = r - j := by
            have htot := Submodule.finrank_add_eq_of_isCompl p.2
            rw [Module.finrank_fin_fun, hp] at htot
            omega
          rw [Nat.card_prod, card_isNilpotent_end_eq hp, card_linearEquiv_eq_card_GL hW]
        rw [Finset.sum_congr rfl (fun p hp => hdim_eq p (Finset.mem_filter.mp hp).2),
          Finset.sum_const, smul_eq_mul]
        congr 1
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact Nat.card_congr
          { toFun := fun ⟨⟨p, hp⟩, hdim⟩ => ⟨p, hp, hdim⟩
            invFun := fun ⟨p, hp, hdim⟩ => ⟨⟨p, hp⟩, hdim⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      · intro p _
        rw [Finset.mem_range, Nat.lt_succ_iff]
        calc Module.finrank K p.1.1 ≤ Module.finrank K V := Submodule.finrank_le p.1.1
          _ = r := Module.finrank_fin_fun K
    rw [hgroup] at hcardFit
    have hGLr_ne : (Nat.card (GL (Fin r) K) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_GL_pos K r).ne'
    rw [eq_div_iff hGLr_ne, Finset.sum_mul]
    have hcast : ((Fintype.card K : ℚ) ^ (r * r)) =
        ∑ j ∈ Finset.range (r + 1),
          ((Nat.card {p : Submodule K V × Submodule K V //
              IsCompl p.1 p.2 ∧ Module.finrank K p.1 = j} : ℚ) *
            ((nilpotentCount K j : ℚ) * (Nat.card (GL (Fin (r - j)) K) : ℚ))) := by
      exact_mod_cast hcardFit
    rw [hcast]
    apply Finset.sum_congr rfl
    intro j hj
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hGLj_ne : (Nat.card (GL (Fin j) K) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_GL_pos K j).ne'
    have hrel : ((Nat.card {p : Submodule K V × Submodule K V //
          IsCompl p.1 p.2 ∧ Module.finrank K p.1 = j} : ℚ) *
        (Nat.card (GL (Fin j) K) : ℚ) * (Nat.card (GL (Fin (r - j)) K) : ℚ)) =
        (Nat.card (GL (Fin r) K) : ℚ) := by
      exact_mod_cast card_isCompl_mul_card_GL K r j hjr
    rw [← hrel]
    field_simp [hGLj_ne]
  cases m with
  | zero =>
    unfold nilpotentCount
    have : Unique {A : Matrix (Fin 0) (Fin 0) K // A ^ 0 = 0} :=
      { default := ⟨0, by ext i; exact Fin.elim0 i⟩
        uniq := fun ⟨A, _⟩ => Subtype.ext (by ext i; exact Fin.elim0 i) }
    rw [Fintype.card_unique]
    simp
  | succ m =>
    have hm1 := hfit (m + 1)
    have hm0 := hfit m
    rw [Finset.sum_range_succ, hm0] at hm1
    have hGL_succ : (Nat.card (GL (Fin (m + 1)) K) : ℚ) =
        (Nat.card (GL (Fin m) K) : ℚ) * (Fintype.card K : ℚ) ^ m *
          ((Fintype.card K : ℚ) ^ (m + 1) - 1) := by
      have h1 := card_GL_succ K m
      have hq1 : 1 ≤ (Fintype.card K) ^ (m + 1) :=
        Nat.one_le_pow (m + 1) (Fintype.card K) Fintype.card_pos
      have := congrArg (Nat.cast (R := ℚ)) h1
      simpa [Nat.cast_sub hq1] using this
    have hGLm1_ne : (Nat.card (GL (Fin (m + 1)) K) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_GL_pos K (m + 1)).ne'
    have hGLm0_ne : (Nat.card (GL (Fin m) K) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_GL_pos K m).ne'
    have hQ : (nilpotentCount K (m + 1) : ℚ) =
        (Fintype.card K : ℚ) ^ ((m + 1) * (m + 1) - (m + 1)) := by
      have hsub : (nilpotentCount K (m + 1) : ℚ) / (Nat.card (GL (Fin (m + 1)) K) : ℚ) =
          (Fintype.card K : ℚ) ^ ((m + 1) * (m + 1)) / (Nat.card (GL (Fin (m + 1)) K) : ℚ) -
          (Fintype.card K : ℚ) ^ (m * m) / (Nat.card (GL (Fin m) K) : ℚ) := by
        linarith
      have hmul : (nilpotentCount K (m + 1) : ℚ) =
          (Fintype.card K : ℚ) ^ ((m + 1) * (m + 1)) -
          (Fintype.card K : ℚ) ^ (m * m) *
            ((Nat.card (GL (Fin (m + 1)) K) : ℚ) / (Nat.card (GL (Fin m) K) : ℚ)) := by
        have := congrArg (· * (Nat.card (GL (Fin (m + 1)) K) : ℚ)) hsub
        field_simp [hGLm1_ne, hGLm0_ne] at this ⊢
        linarith
      rw [hmul, hGL_succ]
      have hratio : ((Nat.card (GL (Fin m) K) : ℚ) * (Fintype.card K : ℚ) ^ m *
          ((Fintype.card K : ℚ) ^ (m + 1) - 1)) / (Nat.card (GL (Fin m) K) : ℚ) =
          (Fintype.card K : ℚ) ^ m * ((Fintype.card K : ℚ) ^ (m + 1) - 1) := by
        field_simp [hGLm0_ne]
      rw [hratio]
      have hexp1 : (m + 1) * (m + 1) - (m + 1) = m * m + m :=
        Nat.sub_eq_of_eq_add (by ring)
      have hexp2 : (m + 1) * (m + 1) = (m * m + m) + (m + 1) := by ring
      rw [hexp1, hexp2, pow_add, pow_add]
      ring
    exact_mod_cast hQ

/-! ### Sharpness at `n = 2` -/

/-- Exact equation of `2 × 2` nilpotent matrices with trace-zero diagonal. -/
theorem nilpotent_2x2_iff {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K)
    (htr : A 0 0 + A 1 1 = 0) :
    A ^ 2 = 0 ↔ A 0 1 * A 1 0 = -(A 0 0) ^ 2 := by
  have h11 : A 1 1 = -A 0 0 := eq_neg_of_add_eq_zero_right htr
  constructor
  · intro h
    have h00 : (A ^ 2) 0 0 = 0 := by simp [h]
    rw [pow_two, Matrix.mul_apply, Fin.sum_univ_two] at h00
    linear_combination h00
  · intro hbc
    ext i j
    rw [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [h11]
    · linear_combination hbc
    · ring
    · ring
    · linear_combination hbc

end NilpotentMatricesPrescribedDiagonalCount
