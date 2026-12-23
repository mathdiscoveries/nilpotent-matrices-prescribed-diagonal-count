/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.RingTheory.Depth.Basic
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.Regular.Category
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness

/-!
# Unmixedness over a Noetherian local ring

If `fs` is a list of elements of the maximal ideal of a Noetherian local ring, `M` is a finitely
generated module of depth at least `|fs| + D`, and every prime of the support of `M` that contains
`fs` has coheight at most `D`, then every associated prime of `M / (fs) M` has coheight at
least `D`.
-/

@[expose] public section

set_option autoImplicit false

namespace NilpotentMatricesPrescribedDiagonalCount

open IsLocalRing Module CategoryTheory Pointwise

universe u

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
  {M : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]

/-- An associated prime of `M` lies strictly below an associated prime of `M / xM`, for `x` a
regular element of the maximal ideal. -/
lemma exists_gt_associatedPrime_quotSMulTop {x : A} (hx : x ∈ maximalIdeal A)
    (hreg : IsSMulRegular M x) (q : PrimeSpectrum A) (hq : IsAssociatedPrime q.asIdeal M) :
    ∃ q' : PrimeSpectrum A, IsAssociatedPrime q'.asIdeal (QuotSMulTop x M) ∧ q < q' := by
  obtain ⟨-, z₀, hz₀⟩ := isAssociatedPrime_iff.mp hq
  have hmem : ∀ a, a ∈ q.asIdeal ↔ a • z₀ = 0 := fun a => by
    rw [hz₀, Submodule.mem_colon_singleton, Submodule.mem_bot]
  have hz₀0 : z₀ ≠ 0 := fun h => q.2.ne_top <| (Ideal.eq_top_iff_one _).mpr <|
    (hmem 1).mpr (by rw [h, smul_zero])
  have hxq : x ∉ q.asIdeal := fun h => hz₀0 <| hreg.right_eq_zero_of_smul ((hmem x).mp h)
  let N : Submodule A M := Submodule.torsionBySet A M q.asIdeal
  have hN : ∀ z, z ∈ N ↔ ∀ a ∈ q.asIdeal, a • z = 0 := fun z => by
    rw [Submodule.mem_torsionBySet_iff]
    exact ⟨fun h a ha => h ⟨a, ha⟩, fun h a => h a a.2⟩
  have hnle : ¬ N ≤ x • (⊤ : Submodule A M) := by
    intro hle
    have h1 : N ≤ maximalIdeal A • N := by
      intro z hz
      obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hle hz)
      refine Submodule.smul_mem_smul hx ((hN y).mpr fun a ha => ?_)
      refine hreg.right_eq_zero_of_smul ?_
      rw [smul_comm]
      exact (hN _).mp hz a ha
    have h2 : N = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ N
      (IsNoetherian.noetherian N) h1 (maximalIdeal_le_jacobson _)
    have h3 : z₀ ∈ N := (hN _).mpr fun a ha => (hmem a).mp ha
    rw [h2] at h3
    exact hz₀0 h3
  obtain ⟨z, hz, hzx⟩ := Set.not_subset.mp hnle
  have hz' : (Submodule.Quotient.mk z : QuotSMulTop x M) ≠ 0 := fun h =>
    hzx ((Submodule.Quotient.mk_eq_zero _).mp h)
  obtain ⟨P, hP, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing A _ hz'
  refine ⟨⟨P, hP.isPrime⟩, hP, lt_of_le_of_ne ?_ ?_⟩
  · intro a ha
    refine hle ?_
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
      (hN z).mp hz a ha, Submodule.Quotient.mk_zero]
  · intro h
    apply hxq
    rw [h]
    refine hle ?_
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul _ _ _ trivial

/-- Depth drops by at most one modulo a regular element. -/
lemma le_depth_quotSMulTop {x : A} (hreg : IsSMulRegular M x) {n : ℕ}
    (h : ((n + 1 : ℕ) : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of A M)) :
    (n : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of A (QuotSMulTop x M)) := by
  have h1 := ModuleCat.depth_min_snd_fst_sub_one_le_trd_right
    (ModuleCat.of A (Shrink.{u} (A ⧸ maximalIdeal A))) _
    (IsSMulRegular.smulShortComplex_shortExact (M := ModuleCat.of A M) hreg)
  refine le_trans (le_inf ?_ ?_) h1
  · exact le_trans (by exact_mod_cast Nat.le_succ n) h
  · calc (n : ℕ∞) = ((n + 1 : ℕ) : ℕ∞) - 1 := by norm_cast
      _ ≤ _ := tsub_le_tsub_right h 1

/-- A nonzero module of positive depth has a regular element in the maximal ideal. -/
lemma exists_regular_of_depth_pos [Nontrivial M]
    (h : 1 ≤ IsLocalRing.depth (ModuleCat.of A M)) :
    ∃ x ∈ maximalIdeal A, IsSMulRegular M x := by
  by_contra! hno
  rw [IsLocalRing.depth_eq_sSup_length_isRegular] at h
  have : sSup {(List.length rs : ℕ∞) | (rs : List A)
      (_ : RingTheory.Sequence.IsRegular (ModuleCat.of A M) rs)
      (_ : ∀ r ∈ rs, r ∈ maximalIdeal A) } ≤ 0 := by
    refine sSup_le ?_
    rintro _ ⟨rs, hrs, hmem, rfl⟩
    cases rs with
    | nil => simp
    | cons r rs =>
      exact absurd ((RingTheory.Sequence.isRegular_cons_iff _ _ _).mp hrs).1
        (hno r (hmem r (by simp)))
  exact absurd (h.trans this) (by simp)

/-- The depth is at most the coheight of every associated prime. -/
lemma le_coheight_of_associatedPrime (n : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M],
    (n : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of A M) →
    ∀ q : PrimeSpectrum A, IsAssociatedPrime q.asIdeal M → (n : ℕ∞) ≤ Order.coheight q := by
  induction n with
  | zero => intro M _ _ _ _ q _; simp
  | succ n ih =>
    intro M _ _ _ h q hq
    have : Nontrivial M := by
      obtain ⟨-, z₀, hz₀⟩ := isAssociatedPrime_iff.mp hq
      refine ⟨z₀, 0, fun h => q.2.ne_top <| (Ideal.eq_top_iff_one _).mpr ?_⟩
      rw [hz₀, Submodule.mem_colon_singleton, h, smul_zero]
      exact zero_mem _
    obtain ⟨x, hx, hreg⟩ := exists_regular_of_depth_pos (A := A) (M := M)
      (le_trans (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)) h)
    obtain ⟨q', hq', hlt⟩ := exists_gt_associatedPrime_quotSMulTop hx hreg q hq
    have h1 := ih (QuotSMulTop x M) (le_depth_quotSMulTop hreg h) q' hq'
    calc ((n + 1 : ℕ) : ℕ∞) = n + 1 := by push_cast; rfl
      _ ≤ Order.coheight q' + 1 := by gcongr
      _ ≤ Order.coheight q := Order.coheight_add_one_le hlt

omit [IsLocalRing A] [IsNoetherianRing A] in
lemma mem_support_quot_iff (q p : PrimeSpectrum A) :
    p ∈ Module.support A (A ⧸ q.asIdeal) ↔ q ≤ p := by
  rw [Module.mem_support_iff_of_finite, Ideal.annihilator_quotient]
  exact Iff.rfl

lemma le_of_add_one_le_add_one {n : ℕ} {y : WithBot ℕ∞} (h : (n : WithBot ℕ∞) + 1 ≤ y + 1) :
    (n : WithBot ℕ∞) ≤ y := by
  induction y using WithBot.recBotCoe with
  | bot => exact absurd h (by rw [WithBot.bot_add, le_bot_iff]; exact WithBot.coe_ne_bot)
  | coe y =>
    induction y using ENat.recTopCoe with
    | top => exact WithBot.coe_le_coe.mpr le_top
    | coe y =>
      have h' : n + 1 ≤ y + 1 := by exact_mod_cast h
      exact_mod_cast Nat.le_of_succ_le_succ h'

/-- One more equation lowers the coheight by at most one. -/
lemma exists_ge_mem_coheight {g : A} (hg : g ∈ maximalIdeal A) (q : PrimeSpectrum A) {n : ℕ}
    (h : ((n + 1 : ℕ) : ℕ∞) ≤ Order.coheight q) :
    ∃ q' : PrimeSpectrum A, q ≤ q' ∧ g ∈ q'.asIdeal ∧ (n : ℕ∞) ≤ Order.coheight q' := by
  obtain ⟨l, hl, hlen⟩ := Order.exists_series_of_le_coheight q h
  have h1 : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ Module.supportDim A (A ⧸ q.asIdeal) := by
    refine Order.le_krullDim_iff.mpr ⟨⟨l.length, fun i => ⟨l i, ?_⟩, fun i => l.step i⟩, hlen⟩
    rw [mem_support_quot_iff, ← hl]
    exact l.head_le i
  have h2 := h1.trans (Module.supportDim_le_supportDim_quotSMulTop_succ (M := A ⧸ q.asIdeal) hg)
  have h3 : (n : WithBot ℕ∞) ≤ Module.supportDim A (QuotSMulTop g (A ⧸ q.asIdeal)) := by
    have : ((n + 1 : ℕ) : WithBot ℕ∞) = (n : WithBot ℕ∞) + 1 := by push_cast; rfl
    rw [this] at h2
    exact le_of_add_one_le_add_one h2
  obtain ⟨s, hs⟩ := Order.le_krullDim_iff.mp h3
  have hmem := (Set.ext_iff.mp (Module.support_quotSMulTop _) _).mp s.head.2
  refine ⟨s.head.1, (mem_support_quot_iff _ _).mp hmem.1, ?_, ?_⟩
  · simpa using hmem.2
  · rw [← hs]
    exact Order.length_le_coheight (p := s.map Subtype.val fun _ _ h => h) le_rfl

/-- A list of further equations lowers the coheight by at most its length. -/
lemma exists_ge_forall_mem_coheight (D : ℕ) (gs : List A) :
    (∀ g ∈ gs, g ∈ maximalIdeal A) → ∀ q : PrimeSpectrum A,
    ((gs.length + D : ℕ) : ℕ∞) ≤ Order.coheight q →
    ∃ q' : PrimeSpectrum A, q ≤ q' ∧ (∀ g ∈ gs, g ∈ q'.asIdeal) ∧ (D : ℕ∞) ≤ Order.coheight q' := by
  induction gs with
  | nil => intro _ q h; exact ⟨q, le_rfl, by simp, by simpa using h⟩
  | cons g gs ih =>
    intro hm q h
    obtain ⟨q₁, h1, h2, h3⟩ := exists_ge_mem_coheight (hm g (by simp)) q
      (n := gs.length + D) (by rw [List.length_cons] at h; convert h using 2; ring)
    obtain ⟨q₂, h4, h5, h6⟩ := ih (fun g hg => hm g (by simp [hg])) q₁ h3
    refine ⟨q₂, h1.trans h4, ?_, h6⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h4 h2
    · exact h5 a ha

/-- **Unmixedness.** Let `M` have depth at least `|fs| + D`, and let every prime of the support of
`M` that contains `fs` have coheight at most `D`. Then every associated prime of `M / (fs) M` has
coheight at least `D`. -/
theorem le_coheight_of_associatedPrime_quotient (D : ℕ) (fs : List A) :
    ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M],
    (∀ f ∈ fs, f ∈ maximalIdeal A) →
    ((fs.length + D : ℕ) : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of A M) →
    (∀ q ∈ Module.support A M, (∀ f ∈ fs, f ∈ q.asIdeal) → Order.coheight q ≤ (D : ℕ∞)) →
    ∀ q : PrimeSpectrum A,
      IsAssociatedPrime q.asIdeal (M ⧸ (Ideal.ofList fs • ⊤ : Submodule A M)) →
      (D : ℕ∞) ≤ Order.coheight q := by
  induction fs with
  | nil =>
    intro M _ _ _ _ hd _ q hq
    refine le_coheight_of_associatedPrime D M (by simpa using hd) q ?_
    have h0 : (Ideal.ofList ([] : List A) • ⊤ : Submodule A M) = ⊥ := by simp
    exact (LinearEquiv.isAssociatedPrime_iff (Submodule.quotEquivOfEqBot _ h0)).mp hq
  | cons f fs ih =>
    intro M _ _ _ hm hd hs q hq
    have hreg : IsSMulRegular M f := by
      by_contra hnreg
      have hmem : f ∈ ⋃ p ∈ associatedPrimes A M, (p : Set A) := by
        rw [biUnion_associatedPrimes_eq_compl_regular]
        exact hnreg
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨p, hp, hfp⟩ := hmem
      let p' : PrimeSpectrum A := ⟨p, hp.isPrime⟩
      have h1 := le_coheight_of_associatedPrime _ M hd p' hp
      obtain ⟨Q, hQ1, hQ2, hQ3⟩ := exists_ge_forall_mem_coheight (D + 1) fs
        (fun g hg => hm g (by simp [hg])) p' (by
          convert h1 using 2
          rw [List.length_cons]; ring)
      have h2 : p' ∈ Module.support A M := by
        rw [Module.mem_support_iff_of_finite]
        have := hp.annihilator_le
        rwa [Submodule.annihilator_top] at this
      have h3 := hs Q (Module.mem_support_mono hQ1 h2) (by
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact hQ1 hfp
        · exact hQ2 g hg)
      have h4 := hQ3.trans h3
      exact absurd (by exact_mod_cast h4 : D + 1 ≤ D) (by omega)
    refine ih (QuotSMulTop f M) (fun g hg => hm g (by simp [hg])) ?_ ?_ q ?_
    · refine le_depth_quotSMulTop hreg ?_
      convert hd using 2
      rw [List.length_cons]; ring
    · intro Q hQ hQf
      rw [Module.support_quotSMulTop] at hQ
      refine hs Q hQ.1 fun g hg => ?_
      rcases List.mem_cons.mp hg with rfl | hg
      · simpa using hQ.2
      · exact hQf g hg
    · exact (LinearEquiv.isAssociatedPrime_iff
        (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M f fs)).mp hq

end NilpotentMatricesPrescribedDiagonalCount
