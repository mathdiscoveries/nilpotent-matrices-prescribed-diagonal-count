/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NilpotentMatricesPrescribedDiagonalCount.Defs
public import NilpotentMatricesPrescribedDiagonalCount.FineHerstein
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Order
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Tactic.Ring

/-!
# Parabolic Fourier Transform (L2) and Zero-Sum Set-Partition Formula (M1)

Pure-kernel Lean 4 proofs (`0 sorry`, `0 native_decide`, standard 3 axioms):
- `parabolic_fourier_nilpotent` (L2): coordinate-free `ord (t i) < ord (t j)` parabolic conjugation
- `prescribed_diag_zero_of_trace_ne_zero` (M1 boundary)
- `zeroDiag_potts_formula` (A1a)
- `prescribed_diag_spanning_subgraph_formula` (M1 form F2)
- `prescribed_diag_set_partition_formula` (M1 form F1)
- `prescribed_diag_extension_poly` (A1 extension invariance)
- `zeroDiagNilpotentCount_eq_eval` (A1b)
-/

@[expose] public section

set_option autoImplicit false

namespace NilpotentMatricesPrescribedDiagonalCount

open Polynomial

private lemma addChar_map_sum_eq_prod {ι A M : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private lemma fintype_card_eq_zero_of_isEmpty {α : Type*} {inst : Fintype α} [IsEmpty α] :
    @Fintype.card α inst = 0 := by
  rw [← @Nat.card_eq_fintype_card α inst]
  exact Nat.card_of_isEmpty

/-! ### Part 1: Coordinate-Free Parabolic Subspace `uMat` and Parabolic Subalgebra `pMat` -/

section Parabolic

variable {K : Type*} [Field K] [Fintype K]

/-- Strictly block-upper matrices relative to a fixed linear ordering `ord : K → ℕ` of diagonal entries `t`. -/
def uMat {n : ℕ} (ord : K → ℕ) (t : Fin n → K) (X : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ i j : Fin n, X i j ≠ 0 → ord (t i) < ord (t j)

/-- Block-upper parabolic matrices relative to `ord ∘ t`. -/
def pMat {n : ℕ} (ord : K → ℕ) (t : Fin n → K) (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ i j : Fin n, A i j ≠ 0 → ord (t i) ≤ ord (t j)

lemma uMat_zero {n : ℕ} (ord : K → ℕ) (t : Fin n → K) : uMat ord t 0 := by
  intro i j h; exact absurd rfl h

lemma uMat_neg {n : ℕ} (ord : K → ℕ) (t : Fin n → K) {X : Matrix (Fin n) (Fin n) K}
    (hX : uMat ord t X) : uMat ord t (-X) := by
  intro i j h
  exact hX i j (by simpa using h)

lemma uMat_add {n : ℕ} (ord : K → ℕ) (t : Fin n → K) {X Y : Matrix (Fin n) (Fin n) K}
    (hX : uMat ord t X) (hY : uMat ord t Y) : uMat ord t (X + Y) := by
  intro i j h
  by_cases hx : X i j = 0
  · apply hY i j
    intro hy
    apply h
    simp [hx, hy]
  · exact hX i j hx

lemma uMat_sub {n : ℕ} (ord : K → ℕ) (t : Fin n → K) {X Y : Matrix (Fin n) (Fin n) K}
    (hX : uMat ord t X) (hY : uMat ord t Y) : uMat ord t (X - Y) := by
  rw [sub_eq_add_neg]
  exact uMat_add ord t hX (uMat_neg ord t hY)

lemma uMat_mul {n : ℕ} (ord : K → ℕ) (t : Fin n → K) {X Y : Matrix (Fin n) (Fin n) K}
    (hX : uMat ord t X) (hY : uMat ord t Y) : uMat ord t (X * Y) := by
  intro i j h
  rw [Matrix.mul_apply] at h
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hx : X i k ≠ 0 := left_ne_zero_of_mul hk
  have hy : Y k j ≠ 0 := right_ne_zero_of_mul hk
  exact lt_trans (hX i k hx) (hY k j hy)

lemma uMat_mul_diag {n : ℕ} (ord : K → ℕ) (t : Fin n → K) {X : Matrix (Fin n) (Fin n) K}
    (hX : uMat ord t X) (s : Fin n → K) : uMat ord t (X * Matrix.diagonal s) := by
  intro i j h
  rw [Matrix.mul_diagonal] at h
  exact hX i j (left_ne_zero_of_mul h)

lemma diag_mul_uMat {n : ℕ} (ord : K → ℕ) (t : Fin n → K) (s : Fin n → K)
    {X : Matrix (Fin n) (Fin n) K} (hX : uMat ord t X) : uMat ord t (Matrix.diagonal s * X) := by
  intro i j h
  rw [Matrix.diagonal_mul] at h
  exact hX i j (right_ne_zero_of_mul h)

lemma uMat_pow_succ {n : ℕ} (ord : K → ℕ) (t : Fin n → K) {X : Matrix (Fin n) (Fin n) K}
    (hX : uMat ord t X) : ∀ k : ℕ, uMat ord t (X ^ (k + 1)) := by
  intro k
  induction k with
  | zero => simpa using hX
  | succ k ih =>
    rw [pow_succ]
    exact uMat_mul ord t ih hX

/-- Every matrix in `uMat ord t` is nilpotent of index at most `n`: `X ^ n = 0`. -/
lemma uMat_pow_n_eq_zero {n : ℕ} (ord : K → ℕ) (t : Fin n → K) {X : Matrix (Fin n) (Fin n) K}
    (hX : uMat ord t X) : X ^ n = 0 := by
  classical
  let rk : Fin n → ℕ := fun i => (Finset.univ.filter fun v : Fin n => ord (t v) < ord (t i)).card
  have hrk_lt : ∀ i : Fin n, rk i < n := by
    intro i
    have hss : (Finset.univ.filter fun v : Fin n => ord (t v) < ord (t i)) ⊂ Finset.univ := by
      rw [Finset.ssubset_univ_iff]
      intro h
      have hmem : i ∈ Finset.univ.filter fun v : Fin n => ord (t v) < ord (t i) := by
        rw [h]; exact Finset.mem_univ i
      rw [Finset.mem_filter] at hmem
      exact lt_irrefl _ hmem.2
    have := Finset.card_lt_card hss
    simpa [rk] using this
  have hrk_mono : ∀ i j : Fin n, ord (t i) < ord (t j) → rk i < rk j := by
    intro i j hij
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro v hv
      rw [Finset.mem_filter] at hv ⊢
      exact ⟨Finset.mem_univ v, lt_trans hv.2 hij⟩
    · intro heq
      have hi : i ∈ Finset.univ.filter fun v : Fin n => ord (t v) < ord (t j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩
      rw [← heq, Finset.mem_filter] at hi
      exact lt_irrefl _ hi.2
  have hstep : ∀ k : ℕ, ∀ i j : Fin n, (X ^ k) i j ≠ 0 → rk i + k ≤ rk j := by
    intro k
    induction k with
    | zero =>
      intro i j h
      by_cases hij : i = j
      · subst hij; omega
      · rw [pow_zero, Matrix.one_apply_ne hij] at h
        exact absurd rfl h
    | succ k ih =>
      intro i j h
      rw [pow_succ, Matrix.mul_apply] at h
      obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have h1 := ih i v (left_ne_zero_of_mul hv)
      have h2 := hrk_mono v j (hX v j (right_ne_zero_of_mul hv))
      omega
  ext i j
  by_contra hne
  have hle := hstep n i j hne
  have hlt := hrk_lt j
  omega

/-- The inverse of `1 + X` (`X ∈ uMat`) is `∑_{s < n} (-X)^s` and lies in `1 + uMat`. -/
def uInv {n : ℕ} (X : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  ∑ s ∈ Finset.range n, (-X) ^ s

lemma one_add_mul_uInv {n : ℕ} (ord : K → ℕ) (t : Fin n → K) {X : Matrix (Fin n) (Fin n) K}
    (hX : uMat ord t X) : (1 + X) * uInv X = 1 := by
  unfold uInv
  have hgeom : ∀ m : ℕ, (1 + X) * ∑ s ∈ Finset.range m, (-X) ^ s = 1 - (-X) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ', add_mul, one_mul, neg_mul]
      abel
  have hpow0 : (-X) ^ n = 0 := uMat_pow_n_eq_zero ord t (uMat_neg ord t hX)
  rw [hgeom n, hpow0, sub_zero]

lemma uInv_mul_one_add {n : ℕ} (ord : K → ℕ) (t : Fin n → K) {X : Matrix (Fin n) (Fin n) K}
    (hX : uMat ord t X) : uInv X * (1 + X) = 1 := by
  unfold uInv
  have hgeom : ∀ m : ℕ, (∑ s ∈ Finset.range m, (-X) ^ s) * (1 + X) = 1 - (-X) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ, mul_add, mul_one, mul_neg]
      abel
  have hpow0 : (-X) ^ n = 0 := uMat_pow_n_eq_zero ord t (uMat_neg ord t hX)
  rw [hgeom n, hpow0, sub_zero]

lemma uMat_uInv_sub_one {n : ℕ} (ord : K → ℕ) (t : Fin n → K) {X : Matrix (Fin n) (Fin n) K}
    (hX : uMat ord t X) : uMat ord t (uInv X - 1) := by
  cases n with
  | zero =>
    intro i; exact Fin.elim0 i
  | succ m =>
    unfold uInv
    rw [Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
    have hsum : ∀ s : Finset ℕ, (∀ k ∈ s, uMat ord t ((-X) ^ (k + 1))) →
        uMat ord t (∑ k ∈ s, (-X) ^ (k + 1)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simpa using uMat_zero ord t
      | @insert a s ha ih =>
        intro h
        rw [Finset.sum_insert ha]
        exact uMat_add ord t (h a (Finset.mem_insert_self a s))
          (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
    exact hsum (Finset.range m) (fun k _ => uMat_pow_succ ord t (uMat_neg ord t hX) k)

/-- Conjugation by `1 + X` maps `D = diag t` into `D + uMat`. -/
lemma uMat_conj_sub_diag {n : ℕ} (ord : K → ℕ) (t : Fin n → K) {X : Matrix (Fin n) (Fin n) K}
    (hX : uMat ord t X) :
    uMat ord t ((1 + X) * Matrix.diagonal t * uInv X - Matrix.diagonal t) := by
  have h1 : (1 + X) * Matrix.diagonal t * uInv X - Matrix.diagonal t =
      (X * Matrix.diagonal t - Matrix.diagonal t * X) * uInv X := by
    have hinv := one_add_mul_uInv ord t hX
    calc (1 + X) * Matrix.diagonal t * uInv X - Matrix.diagonal t
        = (1 + X) * Matrix.diagonal t * uInv X - Matrix.diagonal t * ((1 + X) * uInv X) := by
          rw [hinv, mul_one]
      _ = ((1 + X) * Matrix.diagonal t - Matrix.diagonal t * (1 + X)) * uInv X := by
          noncomm_ring
      _ = (X * Matrix.diagonal t - Matrix.diagonal t * X) * uInv X := by
          noncomm_ring
  rw [h1]
  have hcomm : uMat ord t (X * Matrix.diagonal t - Matrix.diagonal t * X) :=
    uMat_sub ord t (uMat_mul_diag ord t hX t) (diag_mul_uMat ord t t hX)
  have hsplit : uInv X = 1 + (uInv X - 1) := by abel
  rw [hsplit, mul_add, mul_one]
  exact uMat_add ord t hcomm (uMat_mul ord t hcomm (uMat_uInv_sub_one ord t hX))

/-- Conjugation `X ↦ (1 + X) * diag t * (1 + X)⁻¹ - diag t` is injective on `uMat` when `ord` is injective. -/
lemma uMat_conj_injective {n : ℕ} (ord : K → ℕ) (hord : Function.Injective ord) (t : Fin n → K) :
    Function.Injective (fun X : {X : Matrix (Fin n) (Fin n) K // uMat ord t X} =>
      (⟨(1 + X.1) * Matrix.diagonal t * uInv X.1 - Matrix.diagonal t,
        uMat_conj_sub_diag ord t X.2⟩ : {Y : Matrix (Fin n) (Fin n) K // uMat ord t Y})) := by
  rintro ⟨X₁, hX₁⟩ ⟨X₂, hX₂⟩ heq
  have hmat : (1 + X₁) * Matrix.diagonal t * uInv X₁ = (1 + X₂) * Matrix.diagonal t * uInv X₂ := by
    have h0 : (1 + X₁) * Matrix.diagonal t * uInv X₁ - Matrix.diagonal t =
        (1 + X₂) * Matrix.diagonal t * uInv X₂ - Matrix.diagonal t := congrArg Subtype.val heq
    exact sub_left_inj.mp h0
  -- Let U = uInv X₂ * (1 + X₁) = 1 + Z with Z ∈ uMat; then U * D = D * U, so Z * D = D * Z, forcing Z = 0.
  let Z : Matrix (Fin n) (Fin n) K := uInv X₂ * (1 + X₁) - 1
  have hZ : uMat ord t Z := by
    have hsplit : Z = (uInv X₂ - 1) + X₁ + (uInv X₂ - 1) * X₁ := by
      simp only [Z]; noncomm_ring
    rw [hsplit]
    exact uMat_add ord t (uMat_add ord t (uMat_uInv_sub_one ord t hX₂) hX₁)
      (uMat_mul ord t (uMat_uInv_sub_one ord t hX₂) hX₁)
  have hcomm : (1 + Z) * Matrix.diagonal t = Matrix.diagonal t * (1 + Z) := by
    have h1Z : 1 + Z = uInv X₂ * (1 + X₁) := by simp [Z]
    rw [h1Z]
    calc uInv X₂ * (1 + X₁) * Matrix.diagonal t
        = uInv X₂ * ((1 + X₁) * Matrix.diagonal t * uInv X₁) * (1 + X₁) := by
          rw [mul_assoc, mul_assoc, mul_assoc, uInv_mul_one_add ord t hX₁, mul_one]
      _ = uInv X₂ * ((1 + X₂) * Matrix.diagonal t * uInv X₂) * (1 + X₁) := by rw [hmat]
      _ = (uInv X₂ * (1 + X₂)) * Matrix.diagonal t * (uInv X₂ * (1 + X₁)) := by
          simp only [mul_assoc]
      _ = Matrix.diagonal t * (uInv X₂ * (1 + X₁)) := by
          rw [uInv_mul_one_add ord t hX₂, one_mul]
  have hZD : Z * Matrix.diagonal t = Matrix.diagonal t * Z := by
    rw [add_mul, one_mul, mul_add, mul_one] at hcomm
    exact add_left_cancel hcomm
  have hZ0 : Z = 0 := by
    ext i j
    by_contra hne
    have hlt : ord (t i) < ord (t j) := hZ i j hne
    have htne : t j ≠ t i := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have hent : (Z * Matrix.diagonal t) i j = (Matrix.diagonal t * Z) i j := by rw [hZD]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hent
    have hmul : Z i j * (t j - t i) = 0 := by linear_combination hent
    rcases mul_eq_zero.mp hmul with hz | hd
    · exact hne hz
    · exact htne (sub_eq_zero.mp hd)
  have hEq1 : uInv X₂ * (1 + X₁) = 1 := by
    have : Z + 1 = 1 := by rw [hZ0, zero_add]
    simpa [Z] using this
  have hEq2 : 1 + X₁ = 1 + X₂ := by
    calc 1 + X₁ = (1 + X₂) * (uInv X₂ * (1 + X₁)) := by
          rw [← mul_assoc, one_add_mul_uInv ord t hX₂, one_mul]
      _ = (1 + X₂) * 1 := by rw [hEq1]
      _ = 1 + X₂ := mul_one _
  exact Subtype.ext (add_left_cancel hEq2)

/-- Cardinality of `uMat ord t` equals `q^(distinctPairs t)` when `ord` is injective. -/
lemma card_uMat_eq {n : ℕ} (ord : K → ℕ) (hord : Function.Injective ord) (t : Fin n → K) :
    open Classical in
    Fintype.card {X : Matrix (Fin n) (Fin n) K // uMat ord t X} =
      (Fintype.card K) ^ distinctPairs t := by
  classical
  let UIdx := {p : Fin n × Fin n // ord (t p.1) < ord (t p.2)}
  let eMat : {X : Matrix (Fin n) (Fin n) K // uMat ord t X} ≃ (UIdx → K) :=
    { toFun := fun X p => X.1 p.1.1 p.1.2
      invFun := fun f =>
        ⟨fun i j => if h : ord (t i) < ord (t j) then f ⟨(i, j), h⟩ else 0,
         fun i j h => by
           by_contra hnot
           exact h (by simp [hnot])⟩
      left_inv := fun ⟨X, hX⟩ => by
        apply Subtype.ext; ext i j
        by_cases h : ord (t i) < ord (t j)
        · simp [h]
        · simp only [dif_neg h]
          by_contra hne
          exact h (hX i j (Ne.symm hne))
      right_inv := fun f => by
        ext ⟨⟨i, j⟩, h⟩
        simp [h] }
  let PIdx := {p : Fin n × Fin n // p.1 < p.2 ∧ t p.1 ≠ t p.2}
  let eIdx : UIdx ≃ PIdx :=
    { toFun := fun ⟨⟨i, j⟩, h⟩ =>
        if hij : i < j then
          ⟨(i, j), hij, fun heq => by rw [heq] at h; exact lt_irrefl _ h⟩
        else
          have hji : j < i := lt_of_le_of_ne (not_lt.mp hij)
            (fun heq => by rw [heq] at h; exact lt_irrefl _ h)
          ⟨(j, i), hji, fun heq => by rw [heq] at h; exact lt_irrefl _ h⟩
      invFun := fun ⟨⟨i, j⟩, _, hne⟩ =>
        if h : ord (t i) < ord (t j) then ⟨(i, j), h⟩
        else
          have hgt : ord (t j) < ord (t i) :=
            lt_of_le_of_ne (not_lt.mp h) (fun heq => hne (hord heq.symm))
          ⟨(j, i), hgt⟩
      left_inv := fun ⟨⟨i, j⟩, h⟩ => by
        by_cases hij : i < j
        · simp [hij, h]
        · have hji : j < i := lt_of_le_of_ne (not_lt.mp hij)
            (fun heq => by rw [heq] at h; exact lt_irrefl _ h)
          have hnot : ¬ ord (t j) < ord (t i) := not_lt.mpr (le_of_lt h)
          simp [hij, hnot]
      right_inv := fun ⟨⟨i, j⟩, hij, hne⟩ => by
        by_cases h : ord (t i) < ord (t j)
        · simp [h, hij]
        · have hnotji : ¬ j < i := not_lt.mpr (le_of_lt hij)
          simp [h, hnotji] }
  rw [Fintype.card_congr eMat, Fintype.card_fun, Fintype.card_congr eIdx]
  unfold distinctPairs
  rw [Fintype.card_subtype]

/-- Trace orthogonality over `uMat ord t`, for `ord` injective and `ψ` nontrivial:
`∑_{X ∈ uMat} ψ(tr(X * A)) = q^(distinctPairs t) * [pMat ord t A]`. -/
lemma sum_uMat_trace_addChar {n : ℕ} (ord : K → ℕ) (hord : Function.Injective ord)
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (t : Fin n → K) (A : Matrix (Fin n) (Fin n) K) :
    open Classical in
    (∑ X : {X : Matrix (Fin n) (Fin n) K // uMat ord t X}, ψ (Matrix.trace (X.1 * A))) =
      if pMat ord t A then ((Fintype.card K : ℂ) ^ distinctPairs t) else 0 := by
  classical
  let UIdx := {p : Fin n × Fin n // ord (t p.1) < ord (t p.2)}
  let eMat : {X : Matrix (Fin n) (Fin n) K // uMat ord t X} ≃ (UIdx → K) :=
    { toFun := fun X p => X.1 p.1.1 p.1.2
      invFun := fun f =>
        ⟨fun i j => if h : ord (t i) < ord (t j) then f ⟨(i, j), h⟩ else 0,
         fun i j h => by by_contra hnot; exact h (by simp [hnot])⟩
      left_inv := fun ⟨X, hX⟩ => by
        apply Subtype.ext; ext i j
        by_cases h : ord (t i) < ord (t j)
        · simp [h]
        · simp only [dif_neg h]; by_contra hne; exact h (hX i j (Ne.symm hne))
      right_inv := fun f => by ext ⟨⟨i, j⟩, h⟩; simp [h] }
  have htr : ∀ f : UIdx → K,
      Matrix.trace ((eMat.symm f).1 * A) = ∑ p : UIdx, f p * A p.1.2 p.1.1 := by
    intro f
    unfold Matrix.trace Matrix.diag
    simp_rw [Matrix.mul_apply]
    have hprod : (∑ i : Fin n, ∑ j : Fin n, (eMat.symm f).1 i j * A j i) =
        ∑ p : Fin n × Fin n, (eMat.symm f).1 p.1 p.2 * A p.2 p.1 :=
      (Fintype.sum_prod_type (fun p : Fin n × Fin n => (eMat.symm f).1 p.1 p.2 * A p.2 p.1)).symm
    rw [hprod]
    have hfilter : (∑ p : Fin n × Fin n, (eMat.symm f).1 p.1 p.2 * A p.2 p.1) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => ord (t p.1) < ord (t p.2)),
          (eMat.symm f).1 p.1 p.2 * A p.2 p.1 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p _ hp
      rw [Finset.mem_filter] at hp
      have hnot : ¬ ord (t p.1) < ord (t p.2) := fun h => hp ⟨Finset.mem_univ p, h⟩
      simp [eMat, hnot]
    rw [hfilter, Finset.sum_subtype (p := fun p : Fin n × Fin n => ord (t p.1) < ord (t p.2)) _
      (fun _ => by simp)]
    refine Fintype.sum_congr _ _ ?_
    intro ⟨⟨i, j⟩, h⟩
    simp [eMat, h]
  rw [Fintype.sum_equiv eMat _ (fun f => ψ (∑ p : UIdx, f p * A p.1.2 p.1.1))
    (fun X => by rw [← htr (eMat X), eMat.symm_apply_apply])]
  simp_rw [addChar_map_sum_eq_prod]
  rw [(Fintype.prod_sum (fun (p : UIdx) (x : K) => ψ (x * A p.1.2 p.1.1))).symm]
  have hprim : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hψ
  simp_rw [AddChar.sum_mulShift _ hprim]
  have hcardU : Fintype.card UIdx = distinctPairs t := by
    have h1 := card_uMat_eq ord hord t
    rw [Fintype.card_congr eMat, Fintype.card_fun] at h1
    exact Nat.pow_right_injective (Fintype.one_lt_card (α := K)) h1
  by_cases hp : pMat ord t A
  · rw [if_pos hp]
    have hall : ∀ p : UIdx, A p.1.2 p.1.1 = 0 := by
      intro ⟨⟨i, j⟩, hlt⟩
      by_contra hne
      have hle : ord (t j) ≤ ord (t i) := hp j i hne
      dsimp only at hlt
      omega
    simp [hall, hcardU]
  · rw [if_neg hp]
    have hex : ∃ p : UIdx, A p.1.2 p.1.1 ≠ 0 := by
      unfold pMat at hp
      push Not at hp
      rcases hp with ⟨j, i, hne, hlt⟩
      exact ⟨⟨(i, j), hlt⟩, hne⟩
    rcases hex with ⟨p0, hp0⟩
    exact Finset.prod_eq_zero (Finset.mem_univ p0) (by simp [hp0])

/-- For `ord` injective, a block-upper matrix `A ∈ pMat ord t` is nilpotent iff each equal-value
diagonal block is nilpotent, and in that case `tr(diag t * A) = 0`. -/
lemma pMat_nilpotent_block_iff {n : ℕ} (ord : K → ℕ) (hord : Function.Injective ord)
    (t : Fin n → K) {A : Matrix (Fin n) (Fin n) K} (hA : pMat ord t A) :
    open Classical in
    let block (c : K) : Matrix {i : Fin n // t i = c} {i : Fin n // t i = c} K :=
      fun i j => A i.1 j.1
    (A ^ n = 0 ↔ ∀ c : K, (block c) ^ (Fintype.card {i : Fin n // t i = c}) = 0) ∧
    (A ^ n = 0 → Matrix.trace (Matrix.diagonal t * A) = 0) := by
  classical
  intro block
  -- First: powers of A stay in pMat and restrict to powers of each block c.
  have hpow_pMat : ∀ k : ℕ, pMat ord t (A ^ k) := by
    intro k
    induction k with
    | zero =>
      intro i j h
      by_cases hij : i = j
      · subst hij; exact le_rfl
      · rw [pow_zero, Matrix.one_apply_ne hij] at h; exact absurd rfl h
    | succ k ih =>
      intro i j h
      rw [pow_succ, Matrix.mul_apply] at h
      obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      exact le_trans (ih i v (left_ne_zero_of_mul hv)) (hA v j (right_ne_zero_of_mul hv))
  have hpow_block : ∀ (k : ℕ) (c : K) (i j : {i : Fin n // t i = c}),
      (A ^ k) i.1 j.1 = ((block c) ^ k) i j := by
    intro k
    induction k with
    | zero =>
      intro c i j
      by_cases hij : i = j
      · subst hij; simp
      · have hval : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
        simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne hval]
    | succ k ih =>
      intro c i j
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      have hfilt : (∑ v : Fin n, (A ^ k) i.1 v * A v j.1) =
          ∑ v ∈ Finset.univ.filter (fun v : Fin n => t v = c), (A ^ k) i.1 v * A v j.1 := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro v _ hv
        rw [Finset.mem_filter] at hv
        have htv : t v ≠ c := fun h => hv ⟨Finset.mem_univ v, h⟩
        by_contra hmul
        have h1 : ord (t i.1) ≤ ord (t v) := hpow_pMat k i.1 v (left_ne_zero_of_mul hmul)
        have h2 : ord (t v) ≤ ord (t j.1) := hA v j.1 (right_ne_zero_of_mul hmul)
        rw [i.2] at h1
        rw [j.2] at h2
        exact htv (hord (le_antisymm h2 h1))
      rw [hfilt, ← Finset.sum_coe_sort]
      let eSub : ↥(Finset.univ.filter fun v : Fin n => t v = c) ≃ {v : Fin n // t v = c} :=
        { toFun := fun ⟨v, hv⟩ => ⟨v, (Finset.mem_filter.mp hv).2⟩
          invFun := fun ⟨v, hv⟩ => ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Fintype.sum_equiv eSub
        (fun v => (A ^ k) i.1 v.1 * A v.1 j.1)
        (fun v => ((block c) ^ k) i v * block c v j)
        (fun ⟨v, hv⟩ => by rw [ih c i ⟨v, (Finset.mem_filter.mp hv).2⟩]; rfl)
  have hiff : A ^ n = 0 ↔ ∀ c : K, (block c) ^ (Fintype.card {i : Fin n // t i = c}) = 0 := by
    constructor
    · intro hAn c
      let e := Fintype.equivFin {i : Fin n // t i = c}
      have hBn : (block c) ^ n = 0 := by
        ext i j
        rw [← hpow_block n c i j, hAn]
        rfl
      let eAlg := Matrix.reindexAlgEquiv K K e
      let B' : Matrix (Fin (Fintype.card {i : Fin n // t i = c}))
          (Fin (Fintype.card {i : Fin n // t i = c})) K := eAlg (block c)
      have hB'nil : IsNilpotent B' := by
        refine ⟨n, ?_⟩
        have hpow : B' ^ n = eAlg ((block c) ^ n) := (eAlg.map_pow (block c) n).symm
        rw [hpow, hBn, map_zero]
      have hB'0 : B' ^ Fintype.card {i : Fin n // t i = c} = 0 :=
        (matrix_isNilpotent_iff_pow_eq_zero B').mp hB'nil
      have hpow2 : B' ^ Fintype.card {i : Fin n // t i = c} =
          eAlg ((block c) ^ Fintype.card {i : Fin n // t i = c}) :=
        (eAlg.map_pow (block c) _).symm
      rw [hpow2] at hB'0
      exact eAlg.injective (by rwa [map_zero])
    · intro hblocks
      -- Every block c has (A ^ n) restricted to block c equal to 0, hence A^n ∈ uMat ord t,
      -- so (A^n)^n = 0, so A is nilpotent, hence A^n = 0!
      have hu : uMat ord t (A ^ n) := by
        intro i j hne
        have hle : ord (t i) ≤ ord (t j) := hpow_pMat n i j hne
        apply lt_of_le_of_ne hle
        intro heq
        have hteq : t i = t j := hord heq
        let c := t i
        have hm_le : Fintype.card {v : Fin n // t v = c} ≤ n := by
          simpa using Fintype.card_subtype_le (fun v : Fin n => t v = c)
        have hBn : (block c) ^ n = 0 := by
          have h1 : (block c) ^ (Fintype.card {v : Fin n // t v = c} +
              (n - Fintype.card {v : Fin n // t v = c})) = 0 := by
            rw [pow_add, hblocks c, zero_mul]
          rwa [Nat.add_sub_of_le hm_le] at h1
        have h0 : (A ^ n) i j = 0 := by
          have := hpow_block n c ⟨i, rfl⟩ ⟨j, hteq.symm⟩
          rw [hBn] at this
          exact this
        exact hne h0
      have hAnn : (A ^ n) ^ n = 0 := uMat_pow_n_eq_zero ord t hu
      exact (matrix_isNilpotent_iff_pow_eq_zero A).mp ⟨n * n, by rwa [← pow_mul] at hAnn⟩
  refine ⟨hiff, ?_⟩
  intro hAn
  have hblocks := hiff.mp hAn
  -- tr(diag t * A) = ∑ c : K, c * tr(block c) = ∑ c, c * 0 = 0
  unfold Matrix.trace Matrix.diag
  simp_rw [Matrix.diagonal_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := t) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_eq_zero
  intro c _
  have hsum_c : (∑ i ∈ Finset.univ.filter (fun i : Fin n => t i = c), t i * A i i) =
      c * Matrix.trace (block c) := by
    rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]),
      ← Finset.mul_sum]
    congr 1
    unfold Matrix.trace Matrix.diag
    rw [← Finset.sum_coe_sort]
    let eSub : ↥(Finset.univ.filter fun i : Fin n => t i = c) ≃ {i : Fin n // t i = c} :=
      { toFun := fun ⟨i, hi⟩ => ⟨i, (Finset.mem_filter.mp hi).2⟩
        invFun := fun ⟨i, hi⟩ => ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Fintype.sum_equiv eSub (fun i => A i.1 i.1) (fun i => block c i i) (fun _ => rfl)
  rw [hsum_c]
  let e := Fintype.equivFin {i : Fin n // t i = c}
  let eAlg := Matrix.reindexAlgEquiv K K e
  have htr0 : Matrix.trace (block c) = 0 := by
    have htr_eq : Matrix.trace (block c) = Matrix.trace (eAlg (block c)) := by
      unfold Matrix.trace Matrix.diag
      exact Fintype.sum_equiv e (fun i => block c i i) (fun j => (eAlg (block c)) j j)
        (fun i => by simp [eAlg, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply])
    rw [htr_eq]
    apply nilpotent_trace_eq_zero
    have hpow : (eAlg (block c)) ^ Fintype.card {i : Fin n // t i = c} =
        eAlg ((block c) ^ Fintype.card {i : Fin n // t i = c}) :=
      (eAlg.map_pow (block c) _).symm
    rw [hpow, hblocks c, map_zero]
  rw [htr0, mul_zero]

end Parabolic

/-- **(L2) Parabolic Fourier transform of the nilpotent cone,** for any nontrivial `ψ`:
`∑_{A^n = 0} ψ(tr(diag t * A)) = q^(n^2 - n - distinctPairs t)`. -/
theorem parabolic_fourier_nilpotent (K : Type*) [Field K] [Fintype K]
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) {n : ℕ} (t : Fin n → K) :
    open Classical in
    (∑ A : Matrix (Fin n) (Fin n) K with A ^ n = 0,
      ψ (Matrix.trace (Matrix.diagonal t * A))) =
      ((Fintype.card K : ℂ) ^ (n * n - n - distinctPairs t)) := by
  classical
  let ord : K → ℕ := fun x => (Fintype.equivFin K x).1
  have hord : Function.Injective ord := fun a b h => (Fintype.equivFin K).injective (Fin.ext h)
  let H : Matrix (Fin n) (Fin n) K → ℂ := fun M =>
    ∑ A : Matrix (Fin n) (Fin n) K with A ^ n = 0, ψ (Matrix.trace (M * A))
  -- Conjugation invariance of H under any invertible u = 1 + X (X ∈ uMat)
  have hconj : ∀ X : {X : Matrix (Fin n) (Fin n) K // uMat ord t X},
      H ((1 + X.1) * Matrix.diagonal t * uInv X.1) = H (Matrix.diagonal t) := by
    intro ⟨X, hX⟩
    let u : Matrix (Fin n) (Fin n) K := 1 + X
    let v : Matrix (Fin n) (Fin n) K := uInv X
    have huv : u * v = 1 := one_add_mul_uInv ord t hX
    have hvu : v * u = 1 := uInv_mul_one_add ord t hX
    unfold H
    refine Finset.sum_bij (fun A _ => v * A * u) ?_ ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_filter] at hA ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hpow : ∀ k : ℕ, (v * A * u) ^ k = v * A ^ k * u := by
        intro k
        induction k with
        | zero => simp [hvu]
        | succ k ih =>
          rw [pow_succ, pow_succ, ih]
          calc v * A ^ k * u * (v * A * u)
              = v * A ^ k * (u * v) * A * u := by simp only [mul_assoc]
            _ = v * (A ^ k * A) * u := by rw [huv, mul_one]; simp only [mul_assoc]
      rw [hpow, hA.2, mul_zero, zero_mul]
    · intro A₁ _ A₂ _ h
      calc A₁ = (u * v) * A₁ * (u * v) := by rw [huv, one_mul, mul_one]
        _ = u * (v * A₁ * u) * v := by simp only [mul_assoc]
        _ = u * (v * A₂ * u) * v := by rw [h]
        _ = (u * v) * A₂ * (u * v) := by simp only [mul_assoc]
        _ = A₂ := by rw [huv, one_mul, mul_one]
    · intro B hB
      rw [Finset.mem_filter] at hB
      refine ⟨u * B * v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hpow : ∀ k : ℕ, (u * B * v) ^ k = u * B ^ k * v := by
          intro k
          induction k with
          | zero => simp [huv]
          | succ k ih =>
            rw [pow_succ, pow_succ, ih]
            calc u * B ^ k * v * (u * B * v)
                = u * B ^ k * (v * u) * B * v := by simp only [mul_assoc]
              _ = u * (B ^ k * B) * v := by rw [hvu, mul_one]; simp only [mul_assoc]
        rw [hpow, hB.2, mul_zero, zero_mul]
      · calc v * (u * B * v) * u = (v * u) * B * (v * u) := by simp only [mul_assoc]
          _ = B := by rw [hvu, one_mul, mul_one]
    · intro A _
      congr 1
      calc Matrix.trace (u * Matrix.diagonal t * v * A)
          = Matrix.trace (u * (Matrix.diagonal t * v * A)) := by simp only [mul_assoc]
        _ = Matrix.trace ((Matrix.diagonal t * v * A) * u) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (Matrix.diagonal t * (v * A * u)) := by simp only [mul_assoc]
  -- Bijection X ↦ (1 + X) * D * uInv X - D on {X // uMat ord t X}
  let φ : {X : Matrix (Fin n) (Fin n) K // uMat ord t X} →
      {X : Matrix (Fin n) (Fin n) K // uMat ord t X} :=
    fun X => ⟨(1 + X.1) * Matrix.diagonal t * uInv X.1 - Matrix.diagonal t,
      uMat_conj_sub_diag ord t X.2⟩
  have hφ_bij : Function.Bijective φ :=
    (Finite.injective_iff_bijective).mp (uMat_conj_injective ord hord t)
  -- Sum H(D + Y) over Y ∈ uMat equals |uMat| * H(D)
  have havg : ((Fintype.card K : ℂ) ^ distinctPairs t) * H (Matrix.diagonal t) =
      ∑ Y : {Y : Matrix (Fin n) (Fin n) K // uMat ord t Y}, H (Matrix.diagonal t + Y.1) := by
    have hcardC : (Fintype.card {X : Matrix (Fin n) (Fin n) K // uMat ord t X} : ℂ) =
        (Fintype.card K : ℂ) ^ distinctPairs t := by
      exact_mod_cast card_uMat_eq ord hord t
    rw [← hcardC, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    rw [← Fintype.sum_bijective φ hφ_bij (fun X => H (Matrix.diagonal t))
      (fun Y => H (Matrix.diagonal t + Y.1))]
    intro X
    have hadd : Matrix.diagonal t + (φ X).1 = (1 + X.1) * Matrix.diagonal t * uInv X.1 := by
      simp [φ]
    rw [hadd, hconj X]
  -- Swap sums and apply trace orthogonality on uMat
  have hswap : (∑ Y : {Y : Matrix (Fin n) (Fin n) K // uMat ord t Y}, H (Matrix.diagonal t + Y.1)) =
      ((Fintype.card K : ℂ) ^ distinctPairs t) *
        (Fintype.card {A : Matrix (Fin n) (Fin n) K // A ^ n = 0 ∧ pMat ord t A} : ℂ) := by
    unfold H
    rw [Finset.sum_comm]
    have hinner : ∀ A ∈ (Finset.univ.filter fun A : Matrix (Fin n) (Fin n) K => A ^ n = 0),
        (∑ Y : {Y : Matrix (Fin n) (Fin n) K // uMat ord t Y},
          ψ (Matrix.trace ((Matrix.diagonal t + Y.1) * A))) =
        if pMat ord t A then ((Fintype.card K : ℂ) ^ distinctPairs t) else 0 := by
      intro A hA
      have hAn : A ^ n = 0 := (Finset.mem_filter.mp hA).2
      have hfactor : ∀ Y : {Y : Matrix (Fin n) (Fin n) K // uMat ord t Y},
          ψ (Matrix.trace ((Matrix.diagonal t + Y.1) * A)) =
            ψ (Matrix.trace (Matrix.diagonal t * A)) * ψ (Matrix.trace (Y.1 * A)) := by
        intro Y
        rw [add_mul, Matrix.trace_add, AddChar.map_add_eq_mul]
      simp_rw [hfactor, ← Finset.mul_sum, sum_uMat_trace_addChar ord hord ψ hψ t A]
      by_cases hp : pMat ord t A
      · simp only [hp, ↓reduceIte]
        have htr0 : Matrix.trace (Matrix.diagonal t * A) = 0 :=
          (pMat_nilpotent_block_iff ord hord t hp).2 hAn
        rw [htr0, AddChar.map_zero_eq_one, one_mul]
      · simp only [hp, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    rw [Finset.filter_filter, ← Fintype.card_subtype]
  -- Cancel q^(distinctPairs t) ≠ 0
  have hqpow_ne : ((Fintype.card K : ℂ) ^ distinctPairs t) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  have hHeq : H (Matrix.diagonal t) =
      (Fintype.card {A : Matrix (Fin n) (Fin n) K // A ^ n = 0 ∧ pMat ord t A} : ℂ) :=
    mul_left_cancel₀ hqpow_ne (havg.trans hswap)
  rw [show (∑ A : Matrix (Fin n) (Fin n) K with A ^ n = 0,
        ψ (Matrix.trace (Matrix.diagonal t * A))) = H (Matrix.diagonal t) from rfl, hHeq]
  -- Count {A // A^n = 0 ∧ pMat ord t A} using pMat_nilpotent_block_iff and Lemma L1!
  let UIdx := {p : Fin n × Fin n // ord (t p.1) < ord (t p.2)}
  let BlockNil (c : K) :=
    {B : Matrix {i : Fin n // t i = c} {i : Fin n // t i = c} K //
      B ^ Fintype.card {i : Fin n // t i = c} = 0}
  let ePar : {A : Matrix (Fin n) (Fin n) K // A ^ n = 0 ∧ pMat ord t A} ≃
      (UIdx → K) × (∀ c : K, BlockNil c) :=
    { toFun := fun ⟨A, hAn, hp⟩ =>
        (fun p => A p.1.1 p.1.2,
         fun c => ⟨fun i j => A i.1 j.1, (pMat_nilpotent_block_iff ord hord t hp).1.mp hAn c⟩)
      invFun := fun ⟨f, B⟩ =>
        let A : Matrix (Fin n) (Fin n) K := fun i j =>
          if hlt : ord (t i) < ord (t j) then f ⟨(i, j), hlt⟩
          else if heq : t i = t j then (B (t i)).1 ⟨i, rfl⟩ ⟨j, heq.symm⟩
          else 0
        have hp : pMat ord t A := by
          intro i j hne
          by_cases hlt : ord (t i) < ord (t j)
          · exact le_of_lt hlt
          · by_cases heq : t i = t j
            · rw [heq]
            · exfalso; exact hne (by simp [A, hlt, heq])
        have hblocks : ∀ c : K, (fun i j : {i : Fin n // t i = c} => A i.1 j.1) = (B c).1 := by
          intro c
          ext ⟨i, hi⟩ ⟨j, hj⟩
          have heq : t i = t j := hi.trans hj.symm
          have hnot : ¬ ord (t i) < ord (t j) := by rw [heq]; exact lt_irrefl _
          simp only [A, dif_neg hnot, dif_pos heq]
          subst hi
          rfl
        have hAn : A ^ n = 0 :=
          (pMat_nilpotent_block_iff ord hord t hp).1.mpr (fun c => by
            dsimp only
            rw [hblocks c]
            exact (B c).2)
        ⟨A, hAn, hp⟩
      left_inv := fun ⟨A, hAn, hp⟩ => by
        apply Subtype.ext; ext i j
        by_cases hlt : ord (t i) < ord (t j)
        · simp [hlt]
        · by_cases heq : t i = t j
          · simp [hlt, heq]
          · simp only [dif_neg hlt, dif_neg heq]
            by_contra hne
            have hle : ord (t i) ≤ ord (t j) := hp i j (Ne.symm hne)
            have hord_eq : ord (t i) = ord (t j) := le_antisymm hle (not_lt.mp hlt)
            exact heq (hord hord_eq)
      right_inv := fun ⟨f, B⟩ => by
        apply Prod.ext
        · ext ⟨⟨i, j⟩, hlt⟩; simp [hlt]
        · ext c ⟨i, hi⟩ ⟨j, hj⟩
          have heq : t i = t j := hi.trans hj.symm
          have hnot : ¬ ord (t i) < ord (t j) := by rw [heq]; exact lt_irrefl _
          simp only [dif_neg hnot, dif_pos heq]
          subst hi; rfl }
  have hcard_par : Fintype.card {A : Matrix (Fin n) (Fin n) K // A ^ n = 0 ∧ pMat ord t A} =
      (Fintype.card K) ^ (n * n - n - distinctPairs t) := by
    rw [Fintype.card_congr ePar, Fintype.card_prod, Fintype.card_fun, Fintype.card_pi]
    have hcardU : Fintype.card UIdx = distinctPairs t := by
      have h1 := card_uMat_eq ord hord t
      let eMat : {X : Matrix (Fin n) (Fin n) K // uMat ord t X} ≃ (UIdx → K) :=
        { toFun := fun X p => X.1 p.1.1 p.1.2
          invFun := fun f =>
            ⟨fun i j => if h : ord (t i) < ord (t j) then f ⟨(i, j), h⟩ else 0,
             fun i j h => by by_contra hnot; exact h (by simp [hnot])⟩
          left_inv := fun ⟨X, hX⟩ => by
            apply Subtype.ext; ext i j
            by_cases h : ord (t i) < ord (t j)
            · simp [h]
            · simp only [dif_neg h]; by_contra hne; exact h (hX i j (Ne.symm hne))
          right_inv := fun f => by ext ⟨⟨i, j⟩, h⟩; simp [h] }
      rw [Fintype.card_congr eMat, Fintype.card_fun] at h1
      exact Nat.pow_right_injective (Fintype.one_lt_card (α := K)) h1
    rw [hcardU]
    have hblock_card : ∀ c : K,
        Fintype.card (BlockNil c) =
          (Fintype.card K) ^ (Fintype.card {i : Fin n // t i = c} *
            Fintype.card {i : Fin n // t i = c} - Fintype.card {i : Fin n // t i = c}) := by
      intro c
      let m := Fintype.card {i : Fin n // t i = c}
      let e := Fintype.equivFin {i : Fin n // t i = c}
      let eB : BlockNil c ≃ {M : Matrix (Fin m) (Fin m) K // M ^ m = 0} :=
        { toFun := fun ⟨B, hB⟩ =>
            ⟨Matrix.reindex e e B, by
              have h := (Matrix.reindexAlgEquiv K K e).map_pow B m
              rw [hB, map_zero] at h
              exact h.symm⟩
          invFun := fun ⟨M, hM⟩ =>
            ⟨Matrix.reindex e.symm e.symm M, by
              have h := (Matrix.reindexAlgEquiv K K e.symm).map_pow M m
              rw [hM, map_zero] at h
              exact h.symm⟩
          left_inv := fun ⟨B, _⟩ => Subtype.ext (by simp)
          right_inv := fun ⟨M, _⟩ => Subtype.ext (by simp) }
      rw [Fintype.card_congr eB]
      exact fine_herstein_count K m
    simp_rw [hblock_card, Finset.prod_pow_eq_pow_sum, ← pow_add]
    congr 1
    -- Exponent arithmetic: distinctPairs t + ∑ c, (m_c^2 - m_c) = n^2 - n - distinctPairs t
    let mc : K → ℕ := fun c => Fintype.card {i : Fin n // t i = c}
    have hsum_mc : ∑ c : K, mc c = n := by
      simp_rw [mc, Fintype.card_subtype]
      have h := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin n)))
        (t := (Finset.univ : Finset K)) (g := t)
      simpa using h
    have hsum_sq : ∑ c : K, mc c * mc c + 2 * distinctPairs t = n * n := by
      -- Count all pairs (i, j) ∈ Fin n × Fin n by whether t i = t j or t i ≠ t j
      have htotal : Fintype.card (Fin n × Fin n) =
          (Finset.univ.filter fun p : Fin n × Fin n => t p.1 = t p.2).card +
          (Finset.univ.filter fun p : Fin n × Fin n => t p.1 ≠ t p.2).card :=
        (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n × Fin n)))
          (fun p : Fin n × Fin n => t p.1 = t p.2)).symm
      have heq_pairs : (Finset.univ.filter fun p : Fin n × Fin n => t p.1 = t p.2).card =
          ∑ c : K, mc c * mc c := by
        have hfib_eq := Finset.sum_card_fiberwise_eq_card_filter
          (s := Finset.univ.filter fun p : Fin n × Fin n => t p.1 = t p.2)
          (t := (Finset.univ : Finset K)) (g := fun p => t p.1)
        simp only [Finset.mem_univ, Finset.filter_true] at hfib_eq
        rw [← hfib_eq]
        apply Finset.sum_congr rfl
        intro c _
        have hfilt : (Finset.univ.filter fun p : Fin n × Fin n => t p.1 = t p.2).filter
            (fun p => t p.1 = c) =
            (Finset.univ.filter fun i : Fin n => t i = c) ×ˢ
            (Finset.univ.filter fun j : Fin n => t j = c) := by
          ext ⟨i, j⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1.symm.trans h2⟩, fun ⟨h1, h2⟩ => ⟨h1.trans h2.symm, h1⟩⟩
        rw [hfilt, Finset.card_product]
        simp [mc, Fintype.card_subtype]
      have hne_pairs : (Finset.univ.filter fun p : Fin n × Fin n => t p.1 ≠ t p.2).card =
          2 * distinctPairs t := by
        have hdisj : Disjoint
            (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ t p.1 ≠ t p.2)
            (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1 ∧ t p.1 ≠ t p.2) := by
          rw [Finset.disjoint_filter]
          intro p _ h1 h2; exact lt_asymm h1.1 h2.1
        have hunion : (Finset.univ.filter fun p : Fin n × Fin n => t p.1 ≠ t p.2) =
            (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ t p.1 ≠ t p.2) ∪
            (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1 ∧ t p.1 ≠ t p.2) := by
          ext ⟨i, j⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          constructor
          · intro hne
            have hij : i ≠ j := fun h => hne (congrArg t h)
            rcases lt_or_gt_of_ne hij with h | h
            · exact Or.inl ⟨h, hne⟩
            · exact Or.inr ⟨h, hne⟩
          · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        have hswap_card : (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1 ∧ t p.1 ≠ t p.2).card =
            distinctPairs t := by
          unfold distinctPairs
          refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
          · intro ⟨i, j⟩ h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
            exact ⟨h.1, h.2.symm⟩
          · intro ⟨a, b⟩ _ ⟨c, d⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
          · intro ⟨i, j⟩ h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
            exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.symm⟩, rfl⟩
        rw [hunion, Finset.card_union_of_disjoint hdisj, hswap_card]
        unfold distinctPairs
        ring
      rw [Fintype.card_prod, Fintype.card_fin, heq_pairs, hne_pairs] at htotal
      exact htotal.symm
    have hsum_sub : ∑ c : K, (mc c * mc c - mc c) = (∑ c : K, mc c * mc c) - n := by
      have hle : ∀ c : K, mc c ≤ mc c * mc c := fun c => Nat.le_mul_self (mc c)
      have hadd : (∑ c : K, (mc c * mc c - mc c)) + (∑ c : K, mc c) = ∑ c : K, mc c * mc c := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => Nat.sub_add_cancel (hle c)
      rw [hsum_mc] at hadd
      omega
    have hle_sum : n ≤ ∑ c : K, mc c * mc c := by
      rw [← hsum_mc]
      exact Finset.sum_le_sum fun c _ => Nat.le_mul_self (mc c)
    rw [hsum_sub]
    omega
  exact_mod_cast hcard_par

/-! ### Part 2: Fourier Inversion, Potts Form, Spanning-Subgraph Form (F2), and Set-Partition Form (F1) -/

/-- **(M1, boundary) Zero count on nonzero trace:** if `∑ d_i ≠ 0`, `N(d) = 0`. -/
theorem prescribed_diag_zero_of_trace_ne_zero (K : Type*) [Field K] [Fintype K]
    {n : ℕ} (d : Fin n → K) (hd : (∑ i : Fin n, d i) ≠ 0) :
    prescribedDiagNilpotentCount K d = 0 := by
  unfold prescribedDiagNilpotentCount
  have : IsEmpty {A : Matrix (Fin n) (Fin n) K // A ^ n = 0 ∧ Matrix.diag A = d} :=
    ⟨fun ⟨A, hAn, hdiag⟩ => by
      have htr : Matrix.trace A = 0 := nilpotent_trace_eq_zero hAn
      have htr_d : Matrix.trace A = ∑ i : Fin n, d i := by
        unfold Matrix.trace
        rw [hdiag]
      exact hd (htr_d.symm.trans htr)⟩
  exact fintype_card_eq_zero_of_isEmpty

/-- Helper: existence of a nontrivial complex additive character `ψ : AddChar K ℂ` on any finite field `K`. -/
lemma exists_nontrivial_addChar_complex (K : Type*) [Field K] [Fintype K] :
    ∃ ψ : AddChar K ℂ, ψ ≠ 1 := by
  let p := ringChar K
  haveI hp : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  haveI : NeZero p := ⟨hp.1.ne_zero⟩
  let hζ := Complex.isPrimitiveRoot_exp_of_coprime 1 p hp.1.ne_zero (Nat.coprime_one_left p)
  let ψ0 : AddChar (ZMod p) ℂ := AddChar.zmodChar p hζ.pow_eq_one
  have hψ0_prim : ψ0.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root p hζ
  letI : Algebra (ZMod p) K := ZMod.algebra K p
  let ψ : AddChar K ℂ := ψ0.compAddMonoidHom (Algebra.trace (ZMod p) K).toAddMonoidHom
  refine ⟨ψ, ?_⟩
  obtain ⟨a, ha⟩ := FiniteField.trace_to_zmod_nondegenerate K one_ne_zero
  rw [one_mul] at ha
  exact AddChar.ne_one_iff.mpr
    ⟨a, fun hf => ha <| (hψ0_prim.zmod_char_eq_one_iff p <| Algebra.trace (ZMod p) K a).mp hf⟩

/-- Core Fourier inversion identity in `ℂ`, for any nontrivial `ψ`:
`q^n * N(d) = q^(n^2 - n - C(n,2)) * ∑_{t : Fin n → K} ψ(-∑ t_i d_i) * q^(#{i<j : t i = t j})`. -/
lemma fourier_inversion_complex (K : Type*) [Field K] [Fintype K]
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) {n : ℕ} (d : Fin n → K) :
    open Classical in
    ((Fintype.card K : ℂ) ^ n) * (prescribedDiagNilpotentCount K d : ℂ) =
      ((Fintype.card K : ℂ) ^ Nat.choose n 2) *
        ∑ t : Fin n → K,
          ψ (-(∑ i : Fin n, t i * d i)) *
            ((Fintype.card K : ℂ) ^
              (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ t p.1 = t p.2).card) := by
  classical
  have hprim : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hψ
  -- Express q^n * N(d) as ∑_{A^n = 0} ∑_{t : Fin n → K} ψ(∑ t_i (A_ii - d_i))
  have hlhs : ((Fintype.card K : ℂ) ^ n) * (prescribedDiagNilpotentCount K d : ℂ) =
      ∑ A : Matrix (Fin n) (Fin n) K with A ^ n = 0,
        ∑ t : Fin n → K, ψ (∑ i : Fin n, t i * (A i i - d i)) := by
    have hinner : ∀ A : Matrix (Fin n) (Fin n) K,
        (∑ t : Fin n → K, ψ (∑ i : Fin n, t i * (A i i - d i))) =
          if Matrix.diag A = d then (Fintype.card K : ℂ) ^ n else 0 := by
      intro A
      simp_rw [addChar_map_sum_eq_prod]
      rw [(Fintype.prod_sum (fun (i : Fin n) (x : K) => ψ (x * (A i i - d i)))).symm]
      simp_rw [AddChar.sum_mulShift _ hprim]
      by_cases hd : Matrix.diag A = d
      · rw [if_pos hd]
        have hz : ∀ i : Fin n, A i i - d i = 0 := fun i => sub_eq_zero.mpr (congrFun hd i)
        simp [hz]
      · rw [if_neg hd]
        have hex : ∃ i : Fin n, A i i - d i ≠ 0 := by
          by_contra h
          push Not at h
          apply hd; ext i; exact sub_eq_zero.mp (h i)
        rcases hex with ⟨i0, hi0⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])
    simp_rw [hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_comm, Finset.filter_filter]
    congr 2
    unfold prescribedDiagNilpotentCount
    rw [Fintype.card_subtype]
  rw [hlhs, Finset.sum_comm]
  -- Pull out ψ(-∑ t_i d_i) and apply Lemma L2 (parabolic_fourier_nilpotent)
  have hstep : ∀ t : Fin n → K,
      (∑ A : Matrix (Fin n) (Fin n) K with A ^ n = 0,
        ψ (∑ i : Fin n, t i * (A i i - d i))) =
      ψ (-(∑ i : Fin n, t i * d i)) *
        ((Fintype.card K : ℂ) ^ (n * n - n - distinctPairs t)) := by
    intro t
    have hsplit : ∀ A : Matrix (Fin n) (Fin n) K,
        ψ (∑ i : Fin n, t i * (A i i - d i)) =
          ψ (-(∑ i : Fin n, t i * d i)) * ψ (Matrix.trace (Matrix.diagonal t * A)) := by
      intro A
      rw [← AddChar.map_add_eq_mul]
      congr 1
      unfold Matrix.trace Matrix.diag
      simp_rw [Matrix.diagonal_mul, mul_sub]
      rw [Finset.sum_sub_distrib]
      abel
    simp_rw [hsplit, ← Finset.mul_sum, parabolic_fourier_nilpotent K ψ hψ t]
  simp_rw [hstep, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  -- Match powers: n^2 - n - distinctPairs t = C(n, 2) + equalPairs t
  have hpair_sum : distinctPairs t +
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ t p.1 = t p.2).card =
      Nat.choose n 2 := by
    have hdisj : Disjoint
        (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ t p.1 ≠ t p.2)
        (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ t p.1 = t p.2) := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; exact h1.2 h2.2
    have hunion : (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2) =
        (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ t p.1 ≠ t p.2) ∪
        (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ t p.1 = t p.2) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases h : t p.1 = t p.2 <;> simp [h]
    have hlt_card : (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card = Nat.choose n 2 := by
      have h1 : (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card =
          (Finset.powersetCard 2 (Finset.univ : Finset (Fin n))).card := by
        refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_
        · intro ⟨i, j⟩ h
          rw [Finset.mem_filter] at h
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt h.2)⟩
        · intro ⟨a, b⟩ hab ⟨c, d⟩ hcd heq
          rw [Finset.mem_filter] at hab hcd
          have h1 := Finset.mem_insert_self a {b}
          rw [heq, Finset.mem_insert, Finset.mem_singleton] at h1
          have h2 : b ∈ ({c, d} : Finset (Fin n)) := by rw [← heq]; simp
          rw [Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact absurd hab.2 (lt_irrefl _)
          · rfl
          · exact absurd (lt_trans hab.2 hcd.2) (lt_irrefl _)
          · exact absurd hab.2 (lt_irrefl _)
        · intro s hs
          rw [Finset.mem_powersetCard] at hs
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
          rcases lt_or_gt_of_ne hab with h | h
          · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
          · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, Finset.pair_comm b a⟩
      rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    unfold distinctPairs
    rw [← Finset.card_union_of_disjoint hdisj, ← hunion, hlt_card]
  have hexp : n * n - n - distinctPairs t =
      Nat.choose n 2 + (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ t p.1 = t p.2).card := by
    have h2c : 2 * Nat.choose n 2 = n * n - n := by
      rw [Nat.choose_two_right]
      have hdvd : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
      rw [Nat.mul_div_cancel' hdvd, Nat.mul_sub_left_distrib, mul_one]
    omega
  rw [hexp, pow_add]
  ring

/-- **(A1a) Zero-diagonal Potts function-sum identity,** for `n ≥ 1`:
`q^n * Z_n(q) = q^(C(n, 2)) * ∑_{f : Fin n → K} q^(∑_{c : K} C(|f⁻¹(c)|, 2))`. -/
theorem zeroDiag_potts_formula (K : Type*) [Field K] [Fintype K] {n : ℕ} (hn : 1 ≤ n) :
    open Classical in
    (Fintype.card K : ℤ) ^ n * (zeroDiagNilpotentCount K n : ℤ) =
      (Fintype.card K : ℤ) ^ Nat.choose n 2 *
        ∑ f : Fin n → K,
          (Fintype.card K : ℤ) ^
            (∑ c : K, Nat.choose (Finset.univ.filter fun i : Fin n => f i = c).card 2) := by
  classical
  obtain ⟨ψ, hψ⟩ := exists_nontrivial_addChar_complex K
  have hC := fourier_inversion_complex K ψ hψ (fun _ : Fin n => (0 : K))
  have hzero_tr : ∀ t : Fin n → K, ψ (-(∑ i : Fin n, t i * (0 : K))) = 1 := fun t => by simp
  simp_rw [hzero_tr, one_mul] at hC
  have hfiber_eq : ∀ f : Fin n → K,
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ f p.1 = f p.2).card =
        ∑ c : K, Nat.choose (Finset.univ.filter fun i : Fin n => f i = c).card 2 := by
    intro f
    have hfib_card := Finset.sum_card_fiberwise_eq_card_filter
      (s := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ f p.1 = f p.2)
      (t := (Finset.univ : Finset K)) (g := fun p => f p.1)
    simp only [Finset.mem_univ, Finset.filter_true] at hfib_card
    rw [← hfib_card]
    apply Finset.sum_congr rfl
    intro c _
    let S := Finset.univ.filter fun i : Fin n => f i = c
    have h1 : ((Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ f p.1 = f p.2).filter
        fun p => f p.1 = c).card = (Finset.powersetCard 2 S).card := by
      refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_
      · intro ⟨i, j⟩ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
        rw [Finset.mem_powersetCard]
        refine ⟨?_, Finset.card_pair (ne_of_lt h.1.1)⟩
        intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1.2.symm.trans h.2⟩
      · intro ⟨a, b⟩ hab ⟨u, v⟩ huv heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab huv
        have h1 := Finset.mem_insert_self a {b}
        rw [heq, Finset.mem_insert, Finset.mem_singleton] at h1
        have h2 : b ∈ ({u, v} : Finset (Fin n)) := by rw [← heq]; simp
        rw [Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact absurd hab.1.1 (lt_irrefl _)
        · rfl
        · exact absurd (lt_trans hab.1.1 huv.1.1) (lt_irrefl _)
        · exact absurd hab.1.1 (lt_irrefl _)
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
        have ha : f a = c := (Finset.mem_filter.mp (hs.1 (Finset.mem_insert_self a {b}))).2
        have hb : f b = c := (Finset.mem_filter.mp (hs.1 (by simp))).2
        rcases lt_or_gt_of_ne hab with h | h
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, ha.trans hb.symm⟩, ha⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hb.trans ha.symm⟩, hb⟩, Finset.pair_comm b a⟩
    rw [h1, Finset.card_powersetCard]
  simp_rw [hfiber_eq] at hC
  exact_mod_cast hC

/-- **(M1, form F2) Spanning-subgraph formula:** for all `n ≥ 1` and `d : Fin n → K`. -/
theorem prescribed_diag_spanning_subgraph_formula (K : Type*) [Field K] [Fintype K]
    {n : ℕ} (hn : 1 ≤ n) (d : Fin n → K) :
    (prescribedDiagNilpotentCount K d : ℤ) = spanningSubgraphCount K d := by
  classical
  obtain ⟨ψ, hψ⟩ := exists_nontrivial_addChar_complex K
  have hprim : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hψ
  have hC := fourier_inversion_complex K ψ hψ d
  -- Expand q^(#{i<j : t i = t j}) = ∑_{G : SimpleGraph (Fin n)} (q - 1)^|E(G)| * [∀ u v, G.Adj u v → t u = t v]
  let Pairs := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2
  have hexpand : ∀ t : Fin n → K,
      ((Fintype.card K : ℂ) ^
        (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ t p.1 = t p.2).card) =
      ∑ G : SimpleGraph (Fin n),
        if (∀ u v : Fin n, G.Adj u v → t u = t v) then
          ((Fintype.card K : ℂ) - 1) ^ G.edgeFinset.card
        else 0 := by
    intro t
    -- Write LHS as ∏_{p ∈ Pairs} (1 + (if t p.1 = t p.2 then q - 1 else 0))
    have hprod : ((Fintype.card K : ℂ) ^
        (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ t p.1 = t p.2).card) =
        ∏ p ∈ Pairs, (1 + if t p.1 = t p.2 then ((Fintype.card K : ℂ) - 1) else 0) := by
      have hterm : ∀ p ∈ Pairs,
          (1 + if t p.1 = t p.2 then ((Fintype.card K : ℂ) - 1) else 0) =
            if t p.1 = t p.2 then (Fintype.card K : ℂ) else 1 := by
        intro p _; split_ifs <;> ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.prod_const]
      congr 2
      ext p; simp [Pairs]
    rw [hprod, Finset.prod_one_add]
    -- Bijection between subsets E ⊆ Pairs and SimpleGraph (Fin n)
    let toGraph : {E : Finset (Fin n × Fin n) // E ⊆ Pairs} ≃ SimpleGraph (Fin n) :=
      { toFun := fun ⟨E, hE⟩ =>
          { Adj := fun u v => (u, v) ∈ E ∨ (v, u) ∈ E
            symm := ⟨fun _ _ h => h.symm⟩
            loopless := ⟨fun u h => by
              rcases h with h | h
              · exact lt_irrefl u ((Finset.mem_filter.mp (hE h)).2)
              · exact lt_irrefl u ((Finset.mem_filter.mp (hE h)).2)⟩ }
        invFun := fun G =>
          ⟨Pairs.filter fun p => G.Adj p.1 p.2, Finset.filter_subset _ _⟩
        left_inv := fun ⟨E, hE⟩ => by
          apply Subtype.ext; ext ⟨u, v⟩
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨huv, h | h⟩
            · exact h
            · exfalso
              have h1 : u < v := (Finset.mem_filter.mp huv).2
              have h2 : v < u := (Finset.mem_filter.mp (hE h)).2
              exact lt_asymm h1 h2
          · intro h; exact ⟨hE h, Or.inl h⟩
        right_inv := fun G => by
          ext u v
          simp only [Finset.mem_filter, Pairs, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨_, h⟩ | ⟨_, h⟩)
            · exact h
            · exact h.symm
          · intro h
            rcases lt_or_gt_of_ne (G.ne_of_adj h) with hlt | hgt
            · exact Or.inl ⟨hlt, h⟩
            · exact Or.inr ⟨hgt, h.symm⟩ }
    rw [← Finset.sum_coe_sort]
    let hpow_equiv : (Finset.powerset Pairs) ≃ {E : Finset (Fin n × Fin n) // E ⊆ Pairs} :=
      { toFun := fun ⟨E, hE⟩ => ⟨E, Finset.mem_powerset.mp hE⟩
        invFun := fun ⟨E, hE⟩ => ⟨E, Finset.mem_powerset.mpr hE⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine Fintype.sum_equiv (hpow_equiv.trans toGraph) _ _ ?_
    intro ⟨E, hE⟩
    have hEsub : E ⊆ Pairs := Finset.mem_powerset.mp hE
    let G := toGraph ⟨E, hEsub⟩
    have hedge_card : G.edgeFinset.card = E.card := by
      symm
      refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
      · intro ⟨u, v⟩ huv
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact Or.inl huv
      · intro ⟨a, b⟩ hab ⟨c, d⟩ hcd heq
        have ha : a < b := (Finset.mem_filter.mp (hEsub hab)).2
        have hc : c < d := (Finset.mem_filter.mp (hEsub hcd)).2
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd (lt_trans ha hc) (lt_irrefl _)
      · intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
          rcases he with h | h
          · exact ⟨(u, v), h, rfl⟩
          · exact ⟨(v, u), h, Sym2.eq_swap⟩
    have hcond : (∀ p ∈ E, t p.1 = t p.2) ↔ (∀ u v : Fin n, G.Adj u v → t u = t v) := by
      constructor
      · intro h u v huv
        rcases huv with huv | huv
        · exact h (u, v) huv
        · exact (h (v, u) huv).symm
      · intro h ⟨u, v⟩ huv
        exact h u v (Or.inl huv)
    change (∏ i ∈ E, if t i.1 = t i.2 then ((Fintype.card K : ℂ) - 1) else 0) =
      if ∀ u v : Fin n, G.Adj u v → t u = t v then
        ((Fintype.card K : ℂ) - 1) ^ G.edgeFinset.card
      else 0
    by_cases hc : ∀ p ∈ E, t p.1 = t p.2
    · rw [if_pos (hcond.mp hc), hedge_card]
      have hall : ∀ p ∈ E, (if t p.1 = t p.2 then ((Fintype.card K : ℂ) - 1) else 0) =
          (Fintype.card K : ℂ) - 1 := fun p hp => if_pos (hc p hp)
      rw [Finset.prod_congr rfl hall, Finset.prod_const]
    · rw [if_neg (fun h => hc (hcond.mpr h))]
      push_neg at hc
      rcases hc with ⟨p0, hp0, hne⟩
      exact Finset.prod_eq_zero hp0 (if_neg hne)
  simp_rw [hexpand] at hC
  -- Swap sum over t and sum over G
  have hswap : (∑ t : Fin n → K, ψ (-(∑ i : Fin n, t i * d i)) *
      ∑ G : SimpleGraph (Fin n),
        if (∀ u v : Fin n, G.Adj u v → t u = t v) then
          ((Fintype.card K : ℂ) - 1) ^ G.edgeFinset.card
        else 0) =
      ∑ G : SimpleGraph (Fin n),
        ((Fintype.card K : ℂ) - 1) ^ G.edgeFinset.card *
          ∑ t : Fin n → K with (∀ u v : Fin n, G.Adj u v → t u = t v),
            ψ (-(∑ i : Fin n, t i * d i)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro G _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    split_ifs <;> ring
  rw [hswap] at hC
  -- Evaluate the inner character sum over t constant on connected components of G
  have hcomp_sum : ∀ G : SimpleGraph (Fin n),
      (∑ t : Fin n → K with (∀ u v : Fin n, G.Adj u v → t u = t v),
        ψ (-(∑ i : Fin n, t i * d i))) =
      if ∀ c : G.ConnectedComponent, (∑ i with G.connectedComponentMk i = c, d i) = 0 then
        ((Fintype.card K : ℂ) ^ Fintype.card G.ConnectedComponent)
      else 0 := by
    intro G
    -- Functions t constant on adjacent vertices are in bijection with functions x : G.ConnectedComponent → K
    let eConst : {t : Fin n → K // ∀ u v : Fin n, G.Adj u v → t u = t v} ≃
        (G.ConnectedComponent → K) :=
      { toFun := fun ⟨t, ht⟩ =>
          Quot.lift t (fun u v huv => by
            obtain ⟨w⟩ := huv
            induction w with
            | nil => rfl
            | cons hadj _ ih => exact (ht _ _ hadj).trans ih)
        invFun := fun x =>
          ⟨fun i => x (G.connectedComponentMk i),
           fun u v huv => congrArg x (SimpleGraph.ConnectedComponent.sound huv.reachable)⟩
        left_inv := fun ⟨t, _⟩ => Subtype.ext (by ext i; rfl)
        right_inv := fun x => by
          ext c
          induction c using Quot.ind
          rfl }
    rw [← Finset.sum_coe_sort]
    have hcoe : (∑ t : {t : Fin n → K // ∀ u v : Fin n, G.Adj u v → t u = t v},
        ψ (-(∑ i : Fin n, t.1 i * d i))) =
        ∑ x : G.ConnectedComponent → K,
          ψ (∑ c : G.ConnectedComponent, x c * (-(∑ i with G.connectedComponentMk i = c, d i))) := by
      refine Fintype.sum_equiv eConst _ _ ?_
      intro ⟨t, ht⟩
      congr 1
      have hgroup : (∑ i : Fin n, t i * d i) =
          ∑ c : G.ConnectedComponent,
            eConst ⟨t, ht⟩ c * (∑ i with G.connectedComponentMk i = c, d i) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := G.connectedComponentMk) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl
        intro c _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hc : G.connectedComponentMk i = c := (Finset.mem_filter.mp hi).2
        subst hc
        rfl
      rw [hgroup, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro c _
      ring
    have hsub_eq : (∑ t ∈ Finset.univ.filter (fun t : Fin n → K => ∀ u v : Fin n, G.Adj u v → t u = t v),
        ψ (-(∑ i : Fin n, t i * d i))) =
        ∑ t : {t : Fin n → K // ∀ u v : Fin n, G.Adj u v → t u = t v},
          ψ (-(∑ i : Fin n, t.1 i * d i)) := by
      exact Finset.sum_subtype _ (fun _ => by simp) _
    have hfinal : (∑ x : G.ConnectedComponent → K,
        ψ (∑ c : G.ConnectedComponent, x c * (-(∑ i with G.connectedComponentMk i = c, d i)))) =
        if ∀ c : G.ConnectedComponent, (∑ i with G.connectedComponentMk i = c, d i) = 0 then
          ((Fintype.card K : ℂ) ^ Fintype.card G.ConnectedComponent)
        else 0 := by
      simp_rw [addChar_map_sum_eq_prod]
      rw [(Fintype.prod_sum (fun (c : G.ConnectedComponent) (x : K) =>
        ψ (x * (-(∑ i with G.connectedComponentMk i = c, d i))))).symm]
      simp_rw [AddChar.sum_mulShift _ hprim, neg_eq_zero]
      by_cases hall : ∀ c : G.ConnectedComponent, (∑ i with G.connectedComponentMk i = c, d i) = 0
      · rw [if_pos hall]
        simp [hall]
      · rw [if_neg hall]
        push Not at hall
        rcases hall with ⟨c0, hc0⟩
        exact Finset.prod_eq_zero (Finset.mem_univ c0) (by simp [hc0])
    have halign : (∑ t : Finset.univ.filter (fun t : Fin n → K => ∀ u v : Fin n, G.Adj u v → t u = t v),
        ψ (-(∑ i : Fin n, t.1 i * d i))) =
        ∑ t : {t : Fin n → K // ∀ u v : Fin n, G.Adj u v → t u = t v},
          ψ (-(∑ i : Fin n, t.1 i * d i)) := by
      refine Fintype.sum_equiv
        { toFun := fun ⟨t, ht⟩ => ⟨t, (Finset.mem_filter.mp ht).2⟩
          invFun := fun ⟨t, ht⟩ => ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } _ _ (fun _ => rfl)
    rw [halign, hcoe, hfinal]
  simp_rw [hcomp_sum] at hC
  -- Now multiply spanningSubgraphCount by q^n in ℂ and compare with hC!
  have hqn_ne : ((Fintype.card K : ℂ) ^ n) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  have hEqC : (prescribedDiagNilpotentCount K d : ℂ) = (spanningSubgraphCount K d : ℂ) := by
    apply mul_left_cancel₀ hqn_ne
    rw [hC]
    unfold spanningSubgraphCount
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro G _
    split_ifs with hc
    · have hne : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk ⟨0, by omega⟩⟩
      have hcpos : 1 ≤ Fintype.card G.ConnectedComponent := Fintype.card_pos
      have hexp : Nat.choose n 2 + Fintype.card G.ConnectedComponent =
          n + (Nat.choose (n - 1) 2 + (Fintype.card G.ConnectedComponent - 1)) := by
        have hrec : Nat.choose n 2 = Nat.choose (n - 1) 2 + (n - 1) := by
          cases n with
          | zero => omega
          | succ m =>
            simp only [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.choose_one_right]
            ring
        omega
      calc ((Fintype.card K : ℂ) ^ Nat.choose n 2) *
              (((Fintype.card K : ℂ) - 1) ^ G.edgeFinset.card *
                ((Fintype.card K : ℂ) ^ Fintype.card G.ConnectedComponent))
          = ((Fintype.card K : ℂ) ^ (Nat.choose n 2 + Fintype.card G.ConnectedComponent)) *
              ((Fintype.card K : ℂ) - 1) ^ G.edgeFinset.card := by rw [pow_add]; ring
        _ = ((Fintype.card K : ℂ) ^ n) *
              (((Fintype.card K : ℂ) ^ (Nat.choose (n - 1) 2 + (Fintype.card G.ConnectedComponent - 1))) *
                ((Fintype.card K : ℂ) - 1) ^ G.edgeFinset.card) := by
            rw [hexp, pow_add]; ring
    · simp
  exact_mod_cast hEqC

/-! ### Part 3: Grouping Spanning Subgraphs by Connected-Component Partition (Form F1) -/

/-- The `Finpartition` of `Finset.univ : Finset (Fin n)` into connected components of a simple graph `G`. -/
noncomputable def compPartition {n : ℕ} (G : SimpleGraph (Fin n)) :
    Finpartition (Finset.univ : Finset (Fin n)) := by
  classical
  refine
    { parts := Finset.univ.image (fun c : G.ConnectedComponent =>
        Finset.univ.filter fun i : Fin n => G.connectedComponentMk i = c)
      supIndep := ?_
      sup_parts := ?_
      bot_notMem := ?_ }
  · rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_image] at ha hb
    rcases ha with ⟨c1, _, rfl⟩
    rcases hb with ⟨c2, _, rfl⟩
    have hc : c1 ≠ c2 := fun h => hab (by rw [h])
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact hc (h1.symm.trans h2)
  · ext i
    simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_univ, true_and, id_eq]
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    exact ⟨Finset.univ.filter fun j : Fin n => G.connectedComponentMk j = G.connectedComponentMk i,
      ⟨G.connectedComponentMk i, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  · intro h
    rw [Finset.mem_image] at h
    rcases h with ⟨c, _, hc⟩
    obtain ⟨i, hi⟩ := Quot.exists_rep c
    have hmem : i ∈ Finset.univ.filter fun j : Fin n => G.connectedComponentMk j = c :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [hc] at hmem
    exact Finset.notMem_empty i hmem

lemma card_parts_compPartition {n : ℕ} (G : SimpleGraph (Fin n)) :
    (compPartition G).parts.card = Fintype.card G.ConnectedComponent := by
  classical
  unfold compPartition
  dsimp only
  rw [Finset.card_image_of_injective]
  · exact Finset.card_univ
  · intro c1 c2 h
    dsimp only at h
    obtain ⟨i, hi⟩ := Quot.exists_rep c1
    have hmem : i ∈ Finset.univ.filter fun j : Fin n => G.connectedComponentMk j = c2 := by
      rw [← h]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    exact hi.symm.trans (Finset.mem_filter.mp hmem).2

lemma isZeroSumPartition_compPartition_iff {K : Type*} [AddCommMonoid K] {n : ℕ}
    (d : Fin n → K) (G : SimpleGraph (Fin n)) :
    open Classical in
    IsZeroSumPartition d (compPartition G) ↔
      ∀ c : G.ConnectedComponent, (∑ i with G.connectedComponentMk i = c, d i) = 0 := by
  classical
  unfold IsZeroSumPartition compPartition
  simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]

/-- Grouping graphs by their connected-component partition gives the product of `connGraphPoly`! -/
lemma sum_graphs_with_compPartition {n : ℕ} (σ : Finpartition (Finset.univ : Finset (Fin n))) :
    open Classical in
    (∑ G : SimpleGraph (Fin n) with compPartition G = σ,
      (Polynomial.X - 1 : Polynomial ℤ) ^ G.edgeFinset.card) =
      ∏ C ∈ σ.parts, connGraphPoly C.card := by
  classical
  -- For each block C ∈ σ.parts, fix a canonical bijection eC : C ≃ Fin C.card.
  let eBlock : ∀ C : σ.parts, {i : Fin n // i ∈ C.1} ≃ Fin C.1.card := fun C =>
    (Fintype.equivFinOfCardEq (Fintype.card_coe C.1))
  -- Equivalence between {G // compPartition G = σ} and ∀ C : σ.parts, {H : SimpleGraph (Fin C.1.card) // H.Connected}
  let Φ : {G : SimpleGraph (Fin n) // compPartition G = σ} ≃
      (∀ C : σ.parts, {H : SimpleGraph (Fin C.1.card) // H.Connected}) :=
    { toFun := fun ⟨G, hG⟩ C =>
        let e := eBlock C
        let H : SimpleGraph (Fin C.1.card) :=
          { Adj := fun a b => G.Adj (e.symm a).1 (e.symm b).1
            symm := ⟨fun _ _ h => h.symm⟩
            loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩ }
        have hCmem : C.1 ∈ (compPartition G).parts := by rw [hG]; exact C.2
        have hHconn : H.Connected := by
          unfold compPartition at hCmem
          rw [Finset.mem_image] at hCmem
          rcases hCmem with ⟨comp, _, hcomp⟩
          have hne : Nonempty (Fin C.1.card) := by
            have hneC : C.1.Nonempty := σ.nonempty_of_mem_parts C.2
            exact ⟨e ⟨hneC.choose, hneC.choose_spec⟩⟩
          refine SimpleGraph.Connected.mk fun a b => ?_
          have ha : G.connectedComponentMk (e.symm a).1 = comp := by
            have h1 : (e.symm a).1 ∈ Finset.univ.filter fun i : Fin n =>
                G.connectedComponentMk i = comp := hcomp.symm ▸ (e.symm a).2
            exact (Finset.mem_filter.mp h1).2
          have hb : G.connectedComponentMk (e.symm b).1 = comp := by
            have h1 : (e.symm b).1 ∈ Finset.univ.filter fun i : Fin n =>
                G.connectedComponentMk i = comp := hcomp.symm ▸ (e.symm b).2
            exact (Finset.mem_filter.mp h1).2
          have hreach : G.Reachable (e.symm a).1 (e.symm b).1 :=
            SimpleGraph.ConnectedComponent.exact (ha.trans hb.symm)
          obtain ⟨w⟩ := hreach
          -- Lift walk w in G (every vertex on w is reachable from e.symm a, hence in C.1) to H
          have hlift : ∀ {u v : Fin n} (hu : u ∈ C.1) (hv : v ∈ C.1) (p : G.Walk u v),
              H.Reachable (e ⟨u, hu⟩) (e ⟨v, hv⟩) := by
            intro u v hu hv p
            induction p with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons x y z hxy p ih =>
              have hy : y ∈ C.1 := by
                have hx : x ∈ Finset.univ.filter fun i : Fin n =>
                    G.connectedComponentMk i = comp := hcomp.symm ▸ hu
                have hy' : y ∈ Finset.univ.filter fun i : Fin n =>
                    G.connectedComponentMk i = comp :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ y,
                    (SimpleGraph.ConnectedComponent.sound hxy.reachable).symm.trans
                      (Finset.mem_filter.mp hx).2⟩
                exact hcomp ▸ hy'
              have hadj : H.Adj (e ⟨x, hu⟩) (e ⟨y, hy⟩) := by
                show G.Adj (e.symm (e ⟨x, hu⟩)).1 (e.symm (e ⟨y, hy⟩)).1
                simpa using hxy
              exact (SimpleGraph.Adj.reachable hadj).trans (ih hy hv)
          simpa using hlift (e.symm a).2 (e.symm b).2 w
        ⟨H, hHconn⟩
      invFun := fun H =>
        let G : SimpleGraph (Fin n) :=
          { Adj := fun u v =>
              ∃ (C : σ.parts) (hu : u ∈ C.1) (hv : v ∈ C.1),
                (H C).1.Adj (eBlock C ⟨u, hu⟩) (eBlock C ⟨v, hv⟩)
            symm := ⟨fun _ _ ⟨C, hu, hv, h⟩ => ⟨C, hv, hu, h.symm⟩⟩
            loopless := ⟨fun _ ⟨C, _, _, h⟩ => (H C).1.loopless.irrefl _ h⟩ }
        have hreach_iff : ∀ u v : Fin n,
            G.Reachable u v ↔ ∃ C ∈ σ.parts, u ∈ C ∧ v ∈ C := by
          intro u v
          constructor
          · rintro ⟨w⟩
            induction w with
            | @nil u =>
              have hu : u ∈ Finset.univ := Finset.mem_univ u
              rw [← σ.sup_parts, Finset.mem_sup] at hu
              rcases hu with ⟨C, hC, huC⟩
              exact ⟨C, hC, huC, huC⟩
            | @cons x y z hxy _ ih =>
              rcases hxy with ⟨C1, hx1, hy1, _⟩
              rcases ih with ⟨C2, hC2, hy2, hz2⟩
              have hCeq : C1.1 = C2 := by
                by_contra hne
                exact Finset.disjoint_left.mp (σ.disjoint C1.2 hC2 hne) hy1 hy2
              exact ⟨C2, hC2, hCeq ▸ hx1, hz2⟩
          · rintro ⟨C, hC, hu, hv⟩
            let Cb : σ.parts := ⟨C, hC⟩
            obtain ⟨w⟩ := (H Cb).2 (eBlock Cb ⟨u, hu⟩) (eBlock Cb ⟨v, hv⟩)
            have hpush : ∀ {a b : Fin C.card} (p : (H Cb).1.Walk a b),
                G.Reachable (eBlock Cb |>.symm a).1 (eBlock Cb |>.symm b).1 := by
              intro a b p
              induction p with
              | nil => exact SimpleGraph.Reachable.refl _
              | @cons x y z hxy _ ih =>
                have hadj : G.Adj (eBlock Cb |>.symm x).1 (eBlock Cb |>.symm y).1 :=
                  ⟨Cb, (eBlock Cb |>.symm x).2, (eBlock Cb |>.symm y).2, by simpa using hxy⟩
                exact (SimpleGraph.Adj.reachable hadj).trans ih
            simpa using hpush w
        have hcomp_eq : compPartition G = σ := by
          ext C
          unfold compPartition
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨comp, rfl⟩
            obtain ⟨u, hu⟩ := Quot.exists_rep comp
            have hu' : G.connectedComponentMk u = comp := hu
            have hu_mem : u ∈ Finset.univ := Finset.mem_univ u
            rw [← σ.sup_parts, Finset.mem_sup] at hu_mem
            rcases hu_mem with ⟨D, hD, huD⟩
            have hDeq : (Finset.univ.filter fun j : Fin n => G.connectedComponentMk j = comp) = D := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [← hu', SimpleGraph.ConnectedComponent.eq, hreach_iff]
              constructor
              · rintro ⟨E, hE, hjE, huE⟩
                have hED : E = D := by
                  by_contra hne
                  exact Finset.disjoint_left.mp (σ.disjoint hE hD hne) huE huD
                exact hED ▸ hjE
              · intro hjD
                exact ⟨D, hD, hjD, huD⟩
            rwa [hDeq]
          · intro hC
            obtain ⟨u, hu⟩ := σ.nonempty_of_mem_parts hC
            refine ⟨G.connectedComponentMk u, ?_⟩
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [SimpleGraph.ConnectedComponent.eq, hreach_iff]
            constructor
            · rintro ⟨E, hE, hjE, huE⟩
              have hEC : E = C := by
                by_contra hne
                exact Finset.disjoint_left.mp (σ.disjoint hE hC hne) huE hu
              exact hEC ▸ hjE
            · intro hjC
              exact ⟨C, hC, hjC, hu⟩
        ⟨G, hcomp_eq⟩
      left_inv := fun ⟨G, hG⟩ => by
        apply Subtype.ext; ext u v
        constructor
        · rintro ⟨C, hu, hv, hadj⟩
          simpa using hadj
        · intro huv
          have hmem : (Finset.univ.filter fun j : Fin n =>
              G.connectedComponentMk j = G.connectedComponentMk u) ∈ σ.parts := by
            rw [← hG]; unfold compPartition
            exact Finset.mem_image.mpr ⟨G.connectedComponentMk u, Finset.mem_univ _, rfl⟩
          let C : σ.parts := ⟨_, hmem⟩
          have hu : u ∈ C.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
          have hv : v ∈ C.1 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ v,
              (SimpleGraph.ConnectedComponent.sound huv.reachable).symm⟩
          exact ⟨C, hu, hv, by simpa using huv⟩
      right_inv := fun H => by
        ext C a b
        constructor
        · rintro ⟨D, ha, hb, hadj⟩
          have hDC : D = C := by
            apply Subtype.ext
            by_contra hne
            exact Finset.disjoint_left.mp (σ.disjoint D.2 C.2 hne) ha (eBlock C |>.symm a).2
          subst hDC
          simpa using hadj
        · intro hab
          exact ⟨C, (eBlock C |>.symm a).2, (eBlock C |>.symm b).2, by simpa using hab⟩ }
  -- Show edge count is additive over blocks via Finset.card_biUnion (zero dependent Sigma/HEq)
  have hedge_sum : ∀ G : {G : SimpleGraph (Fin n) // compPartition G = σ},
      G.1.edgeFinset.card = ∑ C : σ.parts, (Φ G C).1.edgeFinset.card := by
    rintro ⟨G, hG⟩
    let Eblock : σ.parts → Finset (Sym2 (Fin n)) := fun C =>
      G.edgeFinset.filter fun e => ∀ u ∈ e, u ∈ C.1
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset σ.parts) Eblock := by
      intro C1 _ C2 _ hne
      change Disjoint (Eblock C1) (Eblock C2)
      rw [Finset.disjoint_filter]
      intro e _ h1 h2
      induction e using Sym2.ind with
      | _ u v =>
        have hCne : C1.1 ≠ C2.1 := fun h => hne (Subtype.ext h)
        exact Finset.disjoint_left.mp (σ.disjoint C1.2 C2.2 hCne)
          (h1 u (Sym2.mem_mk_left u v)) (h2 u (Sym2.mem_mk_left u v))
    have hunion : G.edgeFinset = Finset.univ.biUnion Eblock := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Eblock, Finset.mem_filter]
      constructor
      · intro he
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
          have hmem : (Finset.univ.filter fun j : Fin n =>
              G.connectedComponentMk j = G.connectedComponentMk u) ∈ σ.parts := by
            rw [← hG]; unfold compPartition
            exact Finset.mem_image.mpr ⟨G.connectedComponentMk u, Finset.mem_univ _, rfl⟩
          refine ⟨⟨_, hmem⟩, ?_, ?_⟩
          · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact he
          · intro w hw
            rw [Sym2.mem_iff] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
            · exact Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (SimpleGraph.ConnectedComponent.sound he.reachable).symm⟩
      · rintro ⟨_, he, _⟩; exact he
    rw [hunion, Finset.card_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro C _
    symm
    refine Finset.card_bij (fun e _ => Sym2.map (fun a => (eBlock C |>.symm a).1) e) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        simp only [Eblock, Finset.mem_filter, Sym2.map_mk, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet]
        refine ⟨he, fun w hw => ?_⟩
        rw [Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact (eBlock C |>.symm a).2
        · exact (eBlock C |>.symm b).2
    · intro e1 _ e2 _ h
      have hinj : Function.Injective (fun a => (eBlock C |>.symm a).1) :=
        Subtype.val_injective.comp (eBlock C).symm.injective
      exact Sym2.map.injective hinj h
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Eblock, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet] at he
        have hu : u ∈ C.1 := he.2 u (Sym2.mem_mk_left u v)
        have hv : v ∈ C.1 := he.2 v (Sym2.mem_mk_right u v)
        refine ⟨s(eBlock C ⟨u, hu⟩, eBlock C ⟨v, hv⟩), ?_, ?_⟩
        · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          simpa [Φ] using he.1
        · simp [Sym2.map_mk]
  -- Sum over {G // compPartition G = σ} using Φ and factor into product over C ∈ σ.parts
  rw [Finset.sum_subtype (p := fun G : SimpleGraph (Fin n) => compPartition G = σ)
    (Finset.univ.filter fun G : SimpleGraph (Fin n) => compPartition G = σ)
    (fun _ => by simp)]
  have hsum_eq : (∑ G : {G : SimpleGraph (Fin n) // compPartition G = σ},
      (Polynomial.X - 1 : Polynomial ℤ) ^ G.1.edgeFinset.card) =
      ∑ H : (∀ C : σ.parts, {H : SimpleGraph (Fin C.1.card) // H.Connected}),
        ∏ C : σ.parts, (Polynomial.X - 1 : Polynomial ℤ) ^ (H C).1.edgeFinset.card := by
    refine Fintype.sum_equiv Φ _ _ ?_
    intro G
    rw [hedge_sum G, Finset.prod_pow_eq_pow_sum]
  rw [hsum_eq, (Fintype.prod_sum (fun (C : σ.parts)
    (H : {H : SimpleGraph (Fin C.1.card) // H.Connected}) =>
      (Polynomial.X - 1 : Polynomial ℤ) ^ H.1.edgeFinset.card)).symm]
  rw [← Finset.prod_coe_sort σ.parts (fun C => connGraphPoly C.card)]
  apply Finset.prod_congr rfl
  intro C _
  unfold connGraphPoly
  exact (Finset.sum_subtype (p := fun H : SimpleGraph (Fin C.1.card) => H.Connected)
    (Finset.univ.filter fun H : SimpleGraph (Fin C.1.card) => H.Connected)
    (fun _ => by simp)
    (fun H => (Polynomial.X - 1 : Polynomial ℤ) ^ H.edgeFinset.card)).symm

/-- **(M1, form F1) Zero-sum set-partition formula:** for all `n ≥ 1` and `d : Fin n → K`,
`N(d) = P_d(q)`. -/
theorem prescribed_diag_set_partition_formula (K : Type*) [Field K] [Fintype K]
    {n : ℕ} (hn : 1 ≤ n) (d : Fin n → K) :
    (prescribedDiagNilpotentCount K d : ℤ) = (prescribedDiagPoly d).eval (Fintype.card K : ℤ) := by
  classical
  rw [prescribed_diag_spanning_subgraph_formula K hn d]
  unfold spanningSubgraphCount prescribedDiagPoly
  -- Group spanningSubgraphCount over σ = compPartition G
  rw [← Finset.sum_fiberwise_of_maps_to (g := compPartition) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
    Finset.mul_sum]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hσ : IsZeroSumPartition d σ
  · simp only [hσ, ↓reduceIte]
    have hterm : ∀ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) => compPartition G = σ),
        (if ∀ c : G.ConnectedComponent, (∑ i with G.connectedComponentMk i = c, d i) = 0 then
          ((Fintype.card K : ℤ) ^ (Nat.choose (n - 1) 2 + (Fintype.card G.ConnectedComponent - 1))) *
            ((Fintype.card K : ℤ) - 1) ^ G.edgeFinset.card
        else 0) =
        ((Fintype.card K : ℤ) ^ Nat.choose (n - 1) 2) *
          ((Fintype.card K : ℤ) ^ (σ.parts.card - 1)) *
            ((Fintype.card K : ℤ) - 1) ^ G.edgeFinset.card := by
      intro G hG
      have hGeq : compPartition G = σ := (Finset.mem_filter.mp hG).2
      have hcond : ∀ c : G.ConnectedComponent, (∑ i with G.connectedComponentMk i = c, d i) = 0 :=
        (isZeroSumPartition_compPartition_iff d G).mp (hGeq.symm ▸ hσ)
      rw [if_pos hcond, ← card_parts_compPartition G, hGeq, pow_add]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have heval := congrArg (Polynomial.eval (Fintype.card K : ℤ)) (sum_graphs_with_compPartition σ)
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_prod] at heval
    rw [heval, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_prod, mul_assoc]
  · simp only [hσ, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro G hG
    have hGeq : compPartition G = σ := (Finset.mem_filter.mp hG).2
    have hcond : ¬ ∀ c : G.ConnectedComponent, (∑ i with G.connectedComponentMk i = c, d i) = 0 :=
      fun h => hσ (hGeq ▸ (isZeroSumPartition_compPartition_iff d G).mpr h)
    rw [if_neg hcond]

/-- **(A1, extension invariance) Field-extension polynomiality:** for any ring hom `ι : K →+* L`
into a finite field `L`, `N_L(ι ∘ d) = P_d(|L|)`. -/
theorem prescribed_diag_extension_poly {K L : Type*} [Field K] [Field L] [Fintype L]
    (ι : K →+* L) {n : ℕ} (hn : 1 ≤ n) (d : Fin n → K) :
    (prescribedDiagNilpotentCount L (fun i => ι (d i)) : ℤ) =
      (prescribedDiagPoly d).eval (Fintype.card L : ℤ) := by
  classical
  rw [prescribed_diag_set_partition_formula L hn (fun i => ι (d i))]
  congr 1
  unfold prescribedDiagPoly
  congr 1
  apply Finset.sum_congr
  · ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold IsZeroSumPartition
    constructor <;> intro h C hC
    · have h0 := h C hC
      rw [← map_sum] at h0
      exact ι.injective (by simpa using h0)
    · rw [← map_sum, h C hC, map_zero]
  · intro _ _; rfl

/-- **(A1b) Zero-diagonal count equals evaluation of `zeroDiagPoly n`,** for `n ≥ 1`. -/
theorem zeroDiagNilpotentCount_eq_eval (K : Type*) [Field K] [Fintype K]
    {n : ℕ} (hn : 1 ≤ n) :
    (zeroDiagNilpotentCount K n : ℤ) = (zeroDiagPoly n).eval (Fintype.card K : ℤ) := by
  classical
  unfold zeroDiagNilpotentCount
  rw [prescribed_diag_set_partition_formula K hn (fun _ : Fin n => (0 : K))]
  congr 1
  unfold prescribedDiagPoly zeroDiagPoly
  congr 1
  have hfilt : (Finset.univ.filter fun σ : Finpartition (Finset.univ : Finset (Fin n)) =>
      IsZeroSumPartition (fun _ : Fin n => (0 : K)) σ) = Finset.univ := by
    ext σ
    simp [IsZeroSumPartition]
  rw [hfilt]

end NilpotentMatricesPrescribedDiagonalCount
