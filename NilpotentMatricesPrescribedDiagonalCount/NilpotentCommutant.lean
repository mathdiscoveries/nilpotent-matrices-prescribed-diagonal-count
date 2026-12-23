/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NilpotentMatricesPrescribedDiagonalCount.NilpotentBasis
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The commutant of a nilpotent matrix and the diagonal matrices

Let `n ≥ 1` and let `A` be an `n × n` matrix with `A ^ n = 0`. The matrices that commute with `A`,
together with the diagonal matrices, span a space of dimension at least `2n - 1`, and at least `2n`
when `A ^ (n - 1) = 0`. The first count uses a chain basis of `A`; the overlap of the two spaces is
controlled by the kernel of `A`.
-/

@[expose] public section

set_option autoImplicit false

namespace NilpotentMatricesPrescribedDiagonalCount

open Module

universe u v

section Chain

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {φ : Module.End K V} {d : ℕ} {k : Fin d → ℕ} {b : Basis (Σ i, Fin (k i)) K V}

omit [Field K] [AddCommGroup V] [Module K V] in
/-- Two members of the same chain with equal labels have equal positions. -/
theorem chain_index_injective (i : Fin d) :
    Function.Injective fun a : Fin (k i) => (⟨i, a⟩ : Σ i, Fin (k i)) :=
  fun _ _ h => eq_of_heq (Sigma.mk.inj h).2

/-- Powers of the operator move along a chain. -/
theorem chain_pow_apply
    (hb : ∀ i (a : Fin (k i)), φ (b ⟨i, a⟩) =
      if h : (a : ℕ) + 1 < k i then b ⟨i, ⟨a + 1, h⟩⟩ else 0) (c : ℕ) (i : Fin d) (a : Fin (k i)) :
    (φ ^ c) (b ⟨i, a⟩) = if h : (a : ℕ) + c < k i then b ⟨i, ⟨a + c, h⟩⟩ else 0 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    by_cases h : (a : ℕ) + c < k i
    · rw [dite_eq_left h, hb]
      rfl
    · rw [dite_eq_right h, dite_eq_right (by omega), map_zero]

/-- The kernel of `φ ^ (k i)` has dimension at least `k i`, and one more when there is a second
nonempty chain. -/
theorem le_finrank_ker_pow [Module.Finite K V]
    (hb : ∀ i (a : Fin (k i)), φ (b ⟨i, a⟩) =
      if h : (a : ℕ) + 1 < k i then b ⟨i, ⟨a + 1, h⟩⟩ else 0) (i : Fin d) :
    k i ≤ finrank K (LinearMap.ker (φ ^ k i)) ∧
      (0 < k i → (∃ j, j ≠ i ∧ 0 < k j) → k i + 1 ≤ finrank K (LinearMap.ker (φ ^ k i))) := by
  constructor
  · let f : Fin (k i) → LinearMap.ker (φ ^ k i) := fun a => ⟨b ⟨i, a⟩, by
      rw [LinearMap.mem_ker, chain_pow_apply hb, dite_eq_right (by omega)]⟩
    have hf : LinearIndependent K f := by
      apply LinearIndependent.of_comp (Submodule.subtype _)
      exact b.linearIndependent.comp _ (chain_index_injective i)
    simpa using hf.fintype_card_le_finrank
  · rintro hi ⟨j, hji, hj⟩
    let x : Option (Fin (k i)) → Σ i, Fin (k i) := fun o =>
      o.elim ⟨j, ⟨k j - 1, by omega⟩⟩ fun a => ⟨i, a⟩
    have hx : Function.Injective x := by
      rintro (_ | a) (_ | c) h
      · rfl
      · exact absurd (congrArg Sigma.fst h) hji
      · exact absurd (congrArg Sigma.fst h) hji.symm
      · exact congrArg some (chain_index_injective i h)
    let f : Option (Fin (k i)) → LinearMap.ker (φ ^ k i) := fun o => ⟨b (x o), by
      rw [LinearMap.mem_ker]
      rcases o with _ | a
      · exact (chain_pow_apply hb _ _ _).trans (dite_eq_right (by simp only [not_lt]; omega))
      · exact (chain_pow_apply hb _ _ _).trans (dite_eq_right (by omega))⟩
    have hf : LinearIndependent K f := by
      apply LinearIndependent.of_comp (Submodule.subtype _)
      exact b.linearIndependent.comp x hx
    simpa using hf.fintype_card_le_finrank

/-- The coordinates of `φ v` are the shifted coordinates of `v`. -/
theorem chain_repr_apply
    (hb : ∀ i (a : Fin (k i)), φ (b ⟨i, a⟩) =
      if h : (a : ℕ) + 1 < k i then b ⟨i, ⟨a + 1, h⟩⟩ else 0) (i : Fin d) (a : ℕ)
    (h : a + 1 < k i) (v : V) :
    b.repr (φ v) ⟨i, ⟨a + 1, h⟩⟩ = b.repr v ⟨i, ⟨a, by omega⟩⟩ := by
  classical
  have : (Finsupp.lapply ⟨i, ⟨a + 1, h⟩⟩ ∘ₗ b.repr.toLinearMap) ∘ₗ φ =
      Finsupp.lapply ⟨i, ⟨a, by omega⟩⟩ ∘ₗ b.repr.toLinearMap := by
    apply b.ext
    rintro ⟨j, c⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply, b.repr_self, hb]
    by_cases hji : j = i
    · subst hji
      split_ifs with hc
      · rw [b.repr_self, Finsupp.single_apply, Finsupp.single_apply]
        congr 1
        simp [Fin.ext_iff]
      · rw [map_zero, Finsupp.single_apply, ite_eq_right]
        · rfl
        · intro h'
          have := congrArg Fin.val (chain_index_injective _ h')
          simp only at this
          omega
    · rw [Finsupp.single_apply, ite_eq_right fun h' => hji (congrArg Sigma.fst h')]
      split_ifs with hc
      · rw [b.repr_self, Finsupp.single_apply, ite_eq_right fun h' => hji (congrArg Sigma.fst h')]
      · simp
  exact LinearMap.congr_fun this v

/-- The kernel has dimension at most the number of nonempty chains. -/
theorem finrank_ker_le_chains
    (hb : ∀ i (a : Fin (k i)), φ (b ⟨i, a⟩) =
      if h : (a : ℕ) + 1 < k i then b ⟨i, ⟨a + 1, h⟩⟩ else 0) :
    finrank K (LinearMap.ker φ) ≤ Fintype.card {i // 0 < k i} := by
  let f : LinearMap.ker φ →ₗ[K] ({i // 0 < k i} → K) :=
    LinearMap.pi fun i => (Finsupp.lapply ⟨i.1, ⟨k i.1 - 1, by have := i.2; omega⟩⟩ ∘ₗ
      b.repr.toLinearMap) ∘ₗ Submodule.subtype _
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, hv⟩ h0
    apply Subtype.ext
    apply b.repr.injective
    ext ⟨i, a⟩
    rw [ZeroMemClass.coe_zero, map_zero, Finsupp.zero_apply]
    by_cases ha : (a : ℕ) + 1 < k i
    · have := chain_repr_apply hb i a ha v
      rw [LinearMap.mem_ker.mp hv, map_zero] at this
      exact this.symm
    · have h1 : b.repr v ⟨i, ⟨k i - 1, _⟩⟩ = 0 := congrFun h0 ⟨i, by have := a.2; omega⟩
      have h2 : a = ⟨k i - 1, by have := a.2; omega⟩ := Fin.ext (by simp only; have := a.2; omega)
      rw [h2]; exact h1
  simpa using LinearMap.finrank_le_finrank_of_injective hf

end Chain

section Commutant

variable {K : Type u} [Field K] {n : ℕ}

/-- The matrices that commute with `A`. -/
def matCommutant (A : Matrix (Fin n) (Fin n) K) : Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := {Y | A * Y = Y * A}
  zero_mem' := by simp
  add_mem' {Y Z} hY hZ := by
    change A * (Y + Z) = (Y + Z) * A
    rw [mul_add, add_mul, show A * Y = Y * A from hY, show A * Z = Z * A from hZ]
  smul_mem' c Y hY := by
    change A * (c • Y) = (c • Y) * A
    rw [mul_smul_comm, smul_mul_assoc, show A * Y = Y * A from hY]

theorem mem_matCommutant {A Y : Matrix (Fin n) (Fin n) K} :
    Y ∈ matCommutant A ↔ A * Y = Y * A := Iff.rfl

/-- The dimension of the commutant is at least the sum of the dimensions of the kernels of
`A ^ (k i)`. -/
theorem sum_finrank_ker_le_matCommutant (A : Matrix (Fin n) (Fin n) K) {d : ℕ} {k : Fin d → ℕ}
    {b : Basis (Σ i, Fin (k i)) K (Fin n → K)}
    (hb : ∀ i (a : Fin (k i)), A.toLin' (b ⟨i, a⟩) =
      if h : (a : ℕ) + 1 < k i then b ⟨i, ⟨a + 1, h⟩⟩ else 0) :
    ∑ i, finrank K (LinearMap.ker (A.toLin' ^ k i)) ≤ finrank K (matCommutant A) := by
  set φ : Module.End K (Fin n → K) := A.toLin' with hφ
  let g : (∀ i, LinearMap.ker (φ ^ k i)) →ₗ[K] ((Σ i, Fin (k i)) → (Fin n → K)) :=
    LinearMap.pi fun x => (φ ^ (x.2 : ℕ)) ∘ₗ Submodule.subtype _ ∘ₗ LinearMap.proj x.1
  let h : (∀ i, LinearMap.ker (φ ^ k i)) →ₗ[K] Module.End K (Fin n → K) :=
    (b.constr K).toLinearMap ∘ₗ g
  have hh : ∀ w i a, h w (b ⟨i, a⟩) = (φ ^ (a : ℕ)) (w i) := by
    intro w i a
    exact b.constr_basis K _ _
  have hcomm : ∀ w, φ * h w = h w * φ := by
    intro w
    apply b.ext
    rintro ⟨i, a⟩
    rw [Module.End.mul_apply, Module.End.mul_apply, hh, hb, ← Module.End.mul_apply, ← pow_succ']
    split_ifs with hc
    · rw [hh]
    · have : (a : ℕ) + 1 = k i := by have := a.2; omega
      rw [this, map_zero]
      exact (w i).2
  let F : (∀ i, LinearMap.ker (φ ^ k i)) →ₗ[K] matCommutant A :=
    LinearMap.codRestrict _ (LinearMap.toMatrix'.toLinearMap ∘ₗ h) fun w => by
      rw [mem_matCommutant]
      have h1 := congrArg LinearMap.toMatrix' (hcomm w)
      have h2 : LinearMap.toMatrix' φ = A := LinearMap.toMatrix'_toLin' A
      rw [LinearMap.toMatrix'_mul, LinearMap.toMatrix'_mul, h2] at h1
      exact h1
  have hF : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have h0 : h w = 0 := by
      have := congrArg Subtype.val hw
      exact LinearMap.toMatrix'.injective (this.trans (map_zero _).symm)
    funext i
    apply Subtype.ext
    by_cases hi : 0 < k i
    · have := hh w i ⟨0, hi⟩
      rw [h0] at this
      simpa using this.symm
    · have h1 := (w i).2
      have h2 : k i = 0 := by omega
      have h3 : φ ^ k i = 1 := by rw [h2, pow_zero]
      have h4 := LinearMap.congr_fun h3 (w i : Fin n → K)
      exact h4.symm.trans h1
  have := LinearMap.finrank_le_finrank_of_injective hF
  rwa [Module.finrank_pi_fintype] at this

/-- Diagonal matrices commuting with a nilpotent `A` are at most as many as the kernel of `A`
allows: the indices linked by nonzero entries of `A` form classes, and each class carries its
own kernel vector. -/
theorem finrank_matCommutant_inf_diagonal_le (A : Matrix (Fin n) (Fin n) K) {m : ℕ}
    (hA : A ^ m = 0) :
    finrank K ↥(matCommutant A ⊓ LinearMap.range (Matrix.diagonalLinearMap (Fin n) K K)) ≤
      finrank K (LinearMap.ker A.toLin') := by
  classical
  let Q := Quot fun i j : Fin n => A i j ≠ 0
  letI : Fintype Q := Fintype.ofSurjective (Quot.mk _) Quot.mk_surjective
  -- a commuting diagonal matrix is constant on the classes
  have h1 : finrank K ↥(matCommutant A ⊓ LinearMap.range (Matrix.diagonalLinearMap (Fin n) K K)) ≤
      Fintype.card Q := by
    let P : (Q → K) →ₗ[K] Matrix (Fin n) (Fin n) K :=
      Matrix.diagonalLinearMap (Fin n) K K ∘ₗ LinearMap.funLeft K K (Quot.mk _)
    have hle : matCommutant A ⊓ LinearMap.range (Matrix.diagonalLinearMap (Fin n) K K) ≤
        LinearMap.range P := by
      rintro _ ⟨hY, y, rfl⟩
      have hy : ∀ i j, A i j ≠ 0 → y i = y j := by
        intro i j hij
        have hY' : A * Matrix.diagonal y = Matrix.diagonal y * A := hY
        have := congrFun (congrFun hY' i) j
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm] at this
        exact (mul_right_cancel₀ hij this).symm
      exact ⟨Quot.lift y hy, rfl⟩
    calc _ ≤ finrank K (LinearMap.range P) := Submodule.finrank_mono hle
      _ ≤ finrank K (Q → K) := LinearMap.finrank_range_le P
      _ = _ := by simp
  -- the projection to a class commutes with `A`
  let pr : Q → (Fin n → K) →ₗ[K] (Fin n → K) := fun q =>
    LinearMap.pi fun i => if Quot.mk _ i = q then LinearMap.proj i else 0
  have hpr : ∀ q v i, pr q v i = if (Quot.mk _ i : Q) = q then v i else 0 := by
    intro q v i
    simp only [pr, LinearMap.pi_apply]
    split_ifs <;> simp
  have hcomm : ∀ q v, pr q (A.toLin' v) = A.toLin' (pr q v) := by
    intro q v
    funext i
    rw [hpr, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec, Matrix.mulVec, dotProduct,
      dotProduct]
    simp only [hpr]
    by_cases hi : (Quot.mk _ i : Q) = q
    · rw [ite_eq_left hi]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : A i x = 0
      · simp [hx]
      · have hs : (Quot.mk _ i : Q) = Quot.mk _ x := Quot.sound hx
        rw [ite_eq_left (hs.symm.trans hi)]
    · rw [ite_eq_right hi]
      refine (Finset.sum_eq_zero fun x _ => ?_).symm
      by_cases hx : A i x = 0
      · simp [hx]
      · have hs : (Quot.mk _ i : Q) = Quot.mk _ x := Quot.sound hx
        rw [ite_eq_right fun h => hi (hs.trans h), mul_zero]
  have hcommpow : ∀ q (c : ℕ) v, pr q ((A.toLin' ^ c) v) = (A.toLin' ^ c) (pr q v) := by
    intro q c v
    induction c with
    | zero => rfl
    | succ c ih => rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, hcomm, ih]
  -- every class carries a kernel vector
  have hker : ∀ q, ∃ v : Fin n → K, pr q v = v ∧ A.toLin' v = 0 ∧ v ≠ 0 := by
    intro q
    obtain ⟨i, hi⟩ := Quot.mk_surjective q
    let e : Fin n → K := Pi.single i 1
    have he : e ≠ 0 := by
      intro h
      have := congrFun h i
      simp [e] at this
    have hpe : pr q e = e := by
      funext j
      rw [hpr]
      by_cases hj : j = i
      · rw [hj, ite_eq_left hi]
      · simp [e, hj]
    have hex : ∃ c, (A.toLin' ^ c) e = 0 := ⟨m, by rw [← Matrix.toLin'_pow, hA]; simp⟩
    have h0 : Nat.find hex ≠ 0 := by
      intro h
      have := Nat.find_spec hex
      rw [h] at this
      exact he this
    refine ⟨(A.toLin' ^ (Nat.find hex - 1)) e, by rw [hcommpow, hpe], ?_,
      Nat.find_min hex (by omega)⟩
    rw [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)]
    exact Nat.find_spec hex
  choose v hv1 hv2 hv3 using hker
  have hoff : ∀ q q', q' ≠ q → pr q (v q') = 0 := by
    intro q q' hq
    rw [← hv1 q']
    funext i
    rw [hpr, hpr]
    split_ifs with h1 h2
    · exact absurd (h2.symm.trans h1) hq
    · rfl
    · rfl
  have hind : LinearIndependent K fun q => (⟨v q, hv2 q⟩ : LinearMap.ker A.toLin') := by
    apply LinearIndependent.of_comp (Submodule.subtype _)
    rw [Fintype.linearIndependent_iff]
    intro g hg q
    have := congrArg (pr q) hg
    rw [map_sum, map_zero, Finset.sum_eq_single q] at this
    · rw [map_smul] at this
      have h2 : g q • v q = 0 := by rw [← hv1 q]; exact this
      exact (smul_eq_zero.mp h2).resolve_right (hv3 q)
    · intro q' _ hq
      rw [map_smul]
      change g q' • pr q (v q') = 0
      rw [hoff q q' hq, smul_zero]
    · simp
  exact h1.trans hind.fintype_card_le_finrank

/-- **The commutant and the diagonal matrices together.** -/
theorem two_mul_le_finrank_commutant_sup_diagonal (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) K)
    (hA : A ^ n = 0) :
    2 * n - 1 ≤
        finrank K ↥(matCommutant A ⊔ LinearMap.range (Matrix.diagonalLinearMap (Fin n) K K)) ∧
      (A ^ (n - 1) = 0 → 2 * n ≤
        finrank K ↥(matCommutant A ⊔ LinearMap.range (Matrix.diagonalLinearMap (Fin n) K K))) := by
  classical
  have hφ : A.toLin' ^ n = 0 := by rw [← Matrix.toLin'_pow, hA, map_zero]
  obtain ⟨d, k, b, hb⟩ := exists_chain_basis A.toLin' hφ
  have hsum : ∑ i, k i = n := by
    have := finrank_eq_card_basis b
    simpa using this.symm
  have hdiag : finrank K (LinearMap.range (Matrix.diagonalLinearMap (Fin n) K K)) = n := by
    rw [LinearMap.finrank_range_of_inj]
    · simp
    · exact Matrix.diagonal_injective
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (matCommutant A)
    (LinearMap.range (Matrix.diagonalLinearMap (Fin n) K K))
  have hinf := finrank_matCommutant_inf_diagonal_le A hA
  have hker := finrank_ker_le_chains hb
  have hZ := sum_finrank_ker_le_matCommutant A hb
  by_cases h2 : 2 ≤ Fintype.card {i // 0 < k i}
  · have hge : n + Fintype.card {i // 0 < k i} ≤ finrank K (matCommutant A) := by
      refine le_trans ?_ hZ
      refine le_trans (b := ∑ i, (k i + if 0 < k i then 1 else 0)) ?_ ?_
      · rw [Fintype.card_subtype, Finset.card_filter, Finset.sum_add_distrib, hsum]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with hi
      · refine (le_finrank_ker_pow hb i).2 hi ?_
        obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by omega) (⟨i, hi⟩ : {i // 0 < k i})
        exact ⟨j.1, fun h => hj (Subtype.ext h), j.2⟩
      · exact (le_finrank_ker_pow hb i).1
    omega
  · have hge : n ≤ finrank K (matCommutant A) := by
      refine le_trans ?_ hZ
      refine hsum.symm.le.trans ?_
      exact Finset.sum_le_sum fun i _ => (le_finrank_ker_pow hb i).1
    refine ⟨by omega, fun h0 => ?_⟩
    exfalso
    have hpos : ∃ i, 0 < k i := by
      by_contra hcon
      push Not at hcon
      have : ∑ i, k i = 0 := Finset.sum_eq_zero fun i _ => by have := hcon i; omega
      omega
    obtain ⟨i, hi⟩ := hpos
    have hki : k i = n := by
      rw [← hsum]
      refine (Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)).symm
      by_contra hne
      have : 1 < Fintype.card {i // 0 < k i} :=
        Fintype.one_lt_card_iff.mpr ⟨⟨i, hi⟩, ⟨j, by omega⟩, fun h => hj (congrArg Subtype.val h).symm⟩
      omega
    have h3 := chain_pow_apply hb (n - 1) i ⟨0, hi⟩
    rw [← Matrix.toLin'_pow, h0, map_zero, dite_eq_left (by simp only; omega)] at h3
    exact b.ne_zero _ h3.symm

/-- The matrix with zero diagonal and the given off-diagonal entries. -/
def offDiagMatrix : ({p : Fin n × Fin n // p.1 ≠ p.2} → K) →ₗ[K] Matrix (Fin n) (Fin n) K where
  toFun v := Matrix.of fun i j => if h : i ≠ j then v ⟨(i, j), h⟩ else 0
  map_add' v w := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c v := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply]
    split_ifs <;> simp

/-- The off-diagonal vectors whose matrix is trace-orthogonal to the commutant of `A`. -/
def commutantPerp (A : Matrix (Fin n) (Fin n) K) :
    Submodule K ({p : Fin n × Fin n // p.1 ≠ p.2} → K) where
  carrier := {v | ∀ Y ∈ matCommutant A, (offDiagMatrix v * Y).trace = 0}
  zero_mem' := by simp
  add_mem' {v w} hv hw Y hY := by
    rw [map_add, add_mul, Matrix.trace_add, hv Y hY, hw Y hY, add_zero]
  smul_mem' c v hv Y hY := by
    rw [map_smul, smul_mul_assoc, Matrix.trace_smul, hv Y hY, smul_zero]

/-- **Dimension bound for zero-diagonal matrices trace-orthogonal to the commutant of a nilpotent
matrix,** for `n ≥ 1`. -/
theorem finrank_commutantPerp_le (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) K) (hA : A ^ n = 0) :
    finrank K (commutantPerp A) ≤ (n - 1) ^ 2 ∧
      (A ^ (n - 1) = 0 → finrank K (commutantPerp A) + 1 ≤ (n - 1) ^ 2) := by
  classical
  set U := matCommutant A ⊔ LinearMap.range (Matrix.diagonalLinearMap (Fin n) K K) with hU
  let f : commutantPerp A →ₗ[K] Module.Dual K (Matrix (Fin n) (Fin n) K) :=
    (((Matrix.traceLinearMap (Fin n) K K).compRight K ∘ₗ LinearMap.mul K _) ∘ₗ offDiagMatrix) ∘ₗ
      Submodule.subtype _
  have hf : ∀ v Y, f v Y = (offDiagMatrix v.1 * Y).trace := fun _ _ => rfl
  have hmem : ∀ v, f v ∈ U.dualAnnihilator := by
    intro v
    rw [hU, Submodule.dualAnnihilator_sup_eq, Submodule.mem_inf, Submodule.mem_dualAnnihilator,
      Submodule.mem_dualAnnihilator]
    refine ⟨fun Y hY => v.2 Y hY, ?_⟩
    rintro _ ⟨y, rfl⟩
    rw [hf]
    change (offDiagMatrix v.1 * Matrix.diagonal y).trace = 0
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_diagonal]
    simp [offDiagMatrix]
  have hinj : Function.Injective (LinearMap.codRestrict U.dualAnnihilator f hmem) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h0 : ∀ Y, (offDiagMatrix v.1 * Y).trace = 0 := fun Y =>
      LinearMap.congr_fun (congrArg Subtype.val hv) Y
    apply Subtype.ext
    funext ⟨⟨i, j⟩, hij⟩
    have := h0 (Matrix.single j i 1)
    rw [Matrix.trace_mul_single] at this
    simpa [offDiagMatrix, show i ≠ j from hij] using this
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have h3 : finrank K (Matrix (Fin n) (Fin n) K) = n * n := by
    rw [Module.finrank_matrix]; simp
  obtain ⟨h4, h5⟩ := two_mul_le_finrank_commutant_sup_diagonal hn A hA
  rw [← hU] at h4 h5
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h6 : (m + 1) * (m + 1) = m ^ 2 + 2 * m + 1 := by ring
  rw [Nat.add_sub_cancel] at h5 ⊢
  refine ⟨by omega, fun h => ?_⟩
  have := h5 h
  omega

end Commutant

end NilpotentMatricesPrescribedDiagonalCount
