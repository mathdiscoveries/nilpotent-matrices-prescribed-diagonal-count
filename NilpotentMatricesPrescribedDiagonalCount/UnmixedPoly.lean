/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NilpotentMatricesPrescribedDiagonalCount.Unmixed
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Regular.Flat
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Unmixedness in a polynomial ring

If `r` polynomials in `r + D` variables over an algebraically closed field have only primes of
coheight at most `D` above them, then every associated prime of the quotient has coheight at
least `D`.
-/

@[expose] public section

set_option autoImplicit false

namespace NilpotentMatricesPrescribedDiagonalCount

open MvPolynomial IsLocalRing

universe u v

variable {σ : Type u} {F : Type v} [Field F]

/-- The translation `X i ↦ X i + a i`. -/
noncomputable def translate (a : σ → F) : MvPolynomial σ F →ₐ[F] MvPolynomial σ F :=
  aeval fun i => X i + C (a i)

lemma translate_X (a : σ → F) (i : σ) : translate a (X i) = X i + C (a i) := by
  simp [translate]

lemma translate_neg_translate (a : σ → F) (p : MvPolynomial σ F) :
    translate (-a) (translate a p) = p := by
  have : (translate (-a)).comp (translate a) = AlgHom.id F _ := by
    ext i
    simp [translate]
  exact DFunLike.congr_fun this p

/-- A variable outside `s` is a nonzerodivisor modulo the variables in `s`. -/
lemma mem_span_X_of_X_mul_mem {s : Set σ} {i : σ} (hi : i ∉ s) {g : MvPolynomial σ F}
    (h : X i * g ∈ Ideal.span (X '' s : Set (MvPolynomial σ F))) :
    g ∈ Ideal.span (X '' s : Set (MvPolynomial σ F)) := by
  classical
  rw [mem_ideal_span_X_image] at h ⊢
  intro m hm
  obtain ⟨j, hj, hne⟩ := h (Finsupp.single i 1 + m) (by
    rw [mem_support_iff, coeff_X_mul]; exact mem_support_iff.mp hm)
  refine ⟨j, hj, ?_⟩
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  simpa [Finsupp.single_apply, hij] using hne

/-- The same for `X i - a i`. -/
lemma mem_span_X_sub_C_of_mul_mem (a : σ → F) {s : Set σ} {i : σ} (hi : i ∉ s)
    {g : MvPolynomial σ F}
    (h : (X i - C (a i)) * g ∈
      Ideal.span ((fun j => X j - C (a j)) '' s : Set (MvPolynomial σ F))) :
    g ∈ Ideal.span ((fun j => X j - C (a j)) '' s : Set (MvPolynomial σ F)) := by
  have hmap : ∀ p ∈ Ideal.span ((fun j => X j - C (a j)) '' s : Set (MvPolynomial σ F)),
      translate a p ∈ Ideal.span (X '' s : Set (MvPolynomial σ F)) := by
    intro p hp
    have : Ideal.span ((fun j => X j - C (a j)) '' s : Set (MvPolynomial σ F)) ≤
        (Ideal.span (X '' s : Set (MvPolynomial σ F))).comap (translate a).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨j, hj, rfl⟩
      change translate a (X j - C (a j)) ∈ Ideal.span (X '' s : Set (MvPolynomial σ F))
      have : translate a (X j - C (a j)) = X j := by simp [translate]
      rw [this]
      exact Ideal.subset_span ⟨j, hj, rfl⟩
    exact this hp
  have hmap' : ∀ p ∈ Ideal.span (X '' s : Set (MvPolynomial σ F)), translate (-a) p ∈
      Ideal.span ((fun j => X j - C (a j)) '' s : Set (MvPolynomial σ F)) := by
    intro p hp
    have : Ideal.span (X '' s : Set (MvPolynomial σ F)) ≤
        (Ideal.span ((fun j => X j - C (a j)) '' s : Set (MvPolynomial σ F))).comap
          (translate (-a)).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨j, hj, rfl⟩
      change translate (-a) (X j) ∈
        Ideal.span ((fun j => X j - C (a j)) '' s : Set (MvPolynomial σ F))
      have : translate (-a) (X j) = X j - C (a j) := by simp [translate, sub_eq_add_neg]
      rw [this]
      exact Ideal.subset_span ⟨j, hj, rfl⟩
    exact this hp
  have h1 := hmap _ h
  have h2 : translate a ((X i - C (a i)) * g) = X i * translate a g := by simp [translate]
  rw [h2] at h1
  have h3 := hmap' _ (mem_span_X_of_X_mul_mem hi h1)
  rwa [translate_neg_translate] at h3

/-- The elements `X i - a i` form a weakly regular sequence. -/
lemma isWeaklyRegular_X_sub_C (a : σ → F) (l : List σ) (hl : l.Nodup) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ F) (l.map fun i => X i - C (a i)) := by
  refine ⟨fun k hk => ?_⟩
  have hk' : k < l.length := by simpa using hk
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  intro y hy
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hy
  rw [Submodule.Quotient.mk_eq_zero]
  have hI : (Ideal.ofList ((l.map fun i => (X i - C (a i) : MvPolynomial σ F)).take k) • ⊤ :
      Submodule (MvPolynomial σ F) (MvPolynomial σ F)) =
      Ideal.span ((fun j => X j - C (a j)) '' {j | j ∈ l.take k}) := by
    rw [smul_eq_mul, Ideal.mul_top, Ideal.ofList]
    congr 1
    ext x
    rw [← List.map_take, Set.mem_setOf_eq, List.mem_map]
    rfl
  rw [hI] at hy ⊢
  refine mem_span_X_sub_C_of_mul_mem a (i := l[k]) ?_ (by simpa using hy)
  intro hmem
  obtain ⟨j, hj, hjk⟩ := List.mem_take_iff_getElem.mp hmem
  have := (List.Nodup.getElem_inj_iff hl).mp hjk
  omega

/-- The localization of a polynomial ring in `N` variables at a rational point has depth at
least `N`. -/
lemma card_le_depth_localization [Fintype σ] (a : σ → F) (m : Ideal (MvPolynomial σ F))
    [m.IsPrime] (hm : ∀ i, X i - C (a i) ∈ m) :
    ((Fintype.card σ : ℕ) : ℕ∞) ≤ IsLocalRing.depth
      (ModuleCat.of (Localization.AtPrime m) (Localization.AtPrime m)) := by
  have h1 := isWeaklyRegular_X_sub_C a (Finset.univ : Finset σ).toList (Finset.nodup_toList _)
  have h2 := h1.isRegular_of_isLocalization_of_mem (Localization.AtPrime m) m (by
    intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr
    exact hm i)
  rw [IsLocalRing.depth_eq_sSup_length_isRegular]
  refine le_sSup ⟨_, h2, ?_, ?_⟩
  · intro r hr
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ m _).mpr (hm i)
  · simp

/-- A prime in the localization has coheight at most that of its contraction. -/
lemma coheight_le_coheight_comap {R : Type*} [CommRing R] (M : Submonoid R) (S : Type*)
    [CommRing S] [Algebra R S] [IsLocalization M S] (q : PrimeSpectrum S) :
    Order.coheight q ≤ Order.coheight (PrimeSpectrum.comap (algebraMap R S) q) := by
  refine Order.coheight_le_coheight_apply_of_strictMono _ ?_ q
  refine Monotone.strictMono_of_injective (fun x y h => Ideal.comap_mono h) ?_
  exact PrimeSpectrum.localization_comap_injective S M

/-- **Unmixedness in a polynomial ring** over an algebraically closed field. -/
theorem le_coheight_of_associatedPrime_mvPolynomial [IsAlgClosed F] [Fintype σ] (D : ℕ)
    (fs : List (MvPolynomial σ F)) (hcard : Fintype.card σ = fs.length + D)
    (hD : ∀ q : PrimeSpectrum (MvPolynomial σ F), (∀ f ∈ fs, f ∈ q.asIdeal) →
      Order.coheight q ≤ (D : ℕ∞))
    (p : PrimeSpectrum (MvPolynomial σ F))
    (hp : IsAssociatedPrime p.asIdeal (MvPolynomial σ F ⧸ Ideal.ofList fs)) :
    (D : ℕ∞) ≤ Order.coheight p := by
  obtain ⟨-, z, hz⟩ := isAssociatedPrime_iff.mp hp
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hx : ∀ b, b ∈ p.asIdeal ↔ b * x ∈ Ideal.ofList fs := fun b => by
    rw [hz, Submodule.mem_colon_singleton, Submodule.mem_bot, ← Ideal.Quotient.eq_zero_iff_mem,
      map_mul]
    rfl
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p.asIdeal p.2.ne_top
  obtain ⟨a, ha⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp hm
  have hprime : m.IsPrime := hm.isPrime
  have hXm : ∀ i, X i - C (a i) ∈ m := fun i => by
    rw [ha, mem_vanishingIdeal_singleton_iff]; simp
  have hfs : ∀ f ∈ fs, f ∈ p.asIdeal := fun f hf =>
    (hx f).mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span hf))
  let A := Localization.AtPrime m
  let gs : List A := fs.map (algebraMap (MvPolynomial σ F) A)
  have hgs : Ideal.ofList gs = (Ideal.ofList fs).map (algebraMap (MvPolynomial σ F) A) :=
    (Ideal.map_ofList _ _).symm
  have hdisj : Disjoint (m.primeCompl : Set (MvPolynomial σ F)) (p.asIdeal : Set _) :=
    Set.disjoint_left.mpr fun b hb hbp => hb (hpm hbp)
  let p' : PrimeSpectrum A := ⟨p.asIdeal.map (algebraMap (MvPolynomial σ F) A),
    IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl A _ p.2 hdisj⟩
  have hp'c : PrimeSpectrum.comap (algebraMap (MvPolynomial σ F) A) p' = p :=
    PrimeSpectrum.ext (IsLocalization.under_map_of_isPrime_disjoint m.primeCompl A p.2 hdisj)
  have hass : IsAssociatedPrime p'.asIdeal (A ⧸ (Ideal.ofList gs • ⊤ : Submodule A A)) := by
    rw [isAssociatedPrime_iff]
    refine ⟨p'.2, Submodule.Quotient.mk (algebraMap (MvPolynomial σ F) A x), ?_⟩
    have hkey : ∀ c : A, c ∈ (⊥ : Submodule A (A ⧸ (Ideal.ofList gs • ⊤ : Submodule A A))).colon
        {Submodule.Quotient.mk (algebraMap (MvPolynomial σ F) A x)} ↔
        c * algebraMap (MvPolynomial σ F) A x ∈
          (Ideal.ofList fs).map (algebraMap (MvPolynomial σ F) A) := fun c => by
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_eq_zero, smul_eq_mul, smul_eq_mul, Ideal.mul_top, hgs]
    refine le_antisymm ?_ ?_
    · refine Ideal.map_le_iff_le_comap.mpr fun b hb => ?_
      rw [Ideal.mem_comap, hkey, ← map_mul]
      exact Ideal.mem_map_of_mem _ ((hx b).mp hb)
    · intro c hc
      rw [hkey] at hc
      obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq m.primeCompl c
      have h1 : algebraMap (MvPolynomial σ F) A (b * x) ∈
          (Ideal.ofList fs).map (algebraMap (MvPolynomial σ F) A) := by
        have := Ideal.mul_mem_left _ (algebraMap (MvPolynomial σ F) A s) hc
        rwa [← mul_assoc, IsLocalization.mul_mk'_eq_mk'_of_mul, mul_comm (s : MvPolynomial σ F) b,
          IsLocalization.mk'_mul_cancel_right, ← map_mul] at this
      obtain ⟨t, ht, htm⟩ :=
        (IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl A _ _).mp h1
      have h2 : t * b ∈ p.asIdeal := (hx _).mpr (by rwa [mul_assoc])
      have h3 : b ∈ p.asIdeal := (p.2.mem_or_mem h2).resolve_left fun h => ht (hpm h)
      exact (IsLocalization.mk'_mem_iff).mpr (Ideal.mem_map_of_mem _ h3)
  have hfinal := le_coheight_of_associatedPrime_quotient D gs A ?_ ?_ ?_ p' hass
  · exact hfinal.trans ((coheight_le_coheight_comap m.primeCompl A p').trans_eq (by rw [hp'c]))
  · intro g hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ m _).mpr (hpm (hfs f hf))
  · have := card_le_depth_localization a m hXm
    rw [hcard] at this
    simpa [gs] using this
  · intro q _ hq
    refine (coheight_le_coheight_comap m.primeCompl A q).trans (hD _ fun f hf => ?_)
    exact hq _ (List.mem_map.mpr ⟨f, hf, rfl⟩)

end NilpotentMatricesPrescribedDiagonalCount
