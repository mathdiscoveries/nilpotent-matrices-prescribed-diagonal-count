/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NilpotentMatricesPrescribedDiagonalCount.Hessenberg
public import NilpotentMatricesPrescribedDiagonalCount.ParabolicFourier
public import NilpotentMatricesPrescribedDiagonalCount.PolyInvariants
public import NilpotentMatricesPrescribedDiagonalCount.Torus
public import NilpotentMatricesPrescribedDiagonalCount.ZeroLocus
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Further lemmas of the written proof

The written proof states these facts, and the theorems of `Challenge.lean` are proved without them.

- `existsUnique_hessenbergMat`: for `n ≥ 1` and trace-zero `d`, exactly one choice of the first-row
  entries `c j`, `j > 0`, makes the Hessenberg matrix with diagonal `d` nilpotent.
- `sum_nilpotent_addChar_conj`: the character sum over the nilpotent matrices is invariant under
  conjugation.
- `connGraphPoly_four_factored`: the factored form of `c_4`.
- `maxZeroSumParts_eq_iff`: the largest number of blocks is `n` exactly for `d = 0`.
- `torusAct_eq_self_iff_reachable`, `sum_diag_component_eq_zero`, `supportGraph_connected`:
  stabilizers of the diagonal torus in terms of the support graph.
- `card_diagonals_zero_on_components`: the number of diagonals with sum zero on every connected
  component of a fixed graph.
-/

@[expose] public section

set_option autoImplicit false

namespace NilpotentMatricesPrescribedDiagonalCount

open Polynomial

/-! ### The Hessenberg matrix -/

/-- The products `suffixProd d j`, `j > 0`, are linearly independent. -/
lemma suffixProd_coeffs_eq_zero {K : Type*} [Field K] {n : ℕ} (d c : Fin n → K)
    (h : ∑ j : Fin n with 0 < j.1, C (c j) * suffixProd d j = 0) :
    ∀ j : Fin n, 0 < j.1 → c j = 0 := by
  have key : ∀ k : ℕ, ∀ j : Fin n, j.1 = k → 0 < j.1 → c j = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro j hjk hj
      have h1 := congrArg (fun p : Polynomial K => p.coeff (n - 1 - j.1)) h
      simp only [finsetSum_coeff, coeff_C_mul, coeff_zero] at h1
      rw [Finset.sum_eq_single j] at h1
      · have h2 : (suffixProd d j).coeff (n - 1 - j.1) = 1 := by
          rw [← suffixProd_natDegree d j]
          exact (suffixProd_monic d j).coeff_natDegree
        rwa [h2, mul_one] at h1
      · intro i hi hne
        have hi0 : 0 < i.1 := (Finset.mem_filter.mp hi).2
        have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
        · rw [ih i.1 (hjk ▸ hlt) i rfl hi0, zero_mul]
        · rw [coeff_eq_zero_of_natDegree_lt, mul_zero]
          rw [suffixProd_natDegree]
          have := i.2
          omega
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) hnot
  exact fun j hj => key j.1 j rfl hj

/-- Two expansions of one polynomial in the products `suffixProd d j`, `j > 0`, have the same
coefficients at every `j > 0`. -/
lemma suffixProd_coeffs_unique {K : Type*} [Field K] {n : ℕ} (d c c' : Fin n → K)
    (h : ∑ j : Fin n with 0 < j.1, C (c j) * suffixProd d j =
      ∑ j : Fin n with 0 < j.1, C (c' j) * suffixProd d j) :
    ∀ j : Fin n, 0 < j.1 → c j = c' j := by
  have h0 : ∑ j : Fin n with 0 < j.1, C ((c - c') j) * suffixProd d j = 0 := by
    simp only [Pi.sub_apply, C_sub, sub_mul, Finset.sum_sub_distrib, h, sub_self]
  exact fun j hj => sub_eq_zero.mp (suffixProd_coeffs_eq_zero d (c - c') h0 j hj)

/-- For `n ≥ 1` and trace-zero `d` there are first-row entries `c j`, `j > 0`, for which the
Hessenberg matrix with diagonal `d` is nilpotent, and they are unique. The value `c 0` is not an
entry of the matrix. -/
theorem existsUnique_hessenbergMat {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (d : Fin n → K) (hd : (∑ i : Fin n, d i) = 0) :
    ∃ c : Fin n → K, hessenbergMat d c ^ n = 0 ∧
      ∀ c' : Fin n → K, hessenbergMat d c' ^ n = 0 → ∀ j : Fin n, 0 < j.1 → c' j = c j := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hiff : ∀ c : Fin (m + 1) → K, hessenbergMat d c ^ (m + 1) = 0 ↔
      ∑ j : Fin (m + 1) with 0 < j.1, C (c j) * suffixProd d j =
        (∏ i : Fin (m + 1), (X - C (d i))) - X ^ (m + 1) := by
    intro c
    rw [pow_card_eq_zero_iff_charpoly, hessenbergMat_charpoly]
    constructor
    · intro h; rw [← h]; ring
    · intro h; rw [h]; ring
  have hex : ∃ c : Fin (m + 1) → K,
      ∑ j : Fin (m + 1) with 0 < j.1, C (c j) * suffixProd d j =
        (∏ i : Fin (m + 1), (X - C (d i))) - X ^ (m + 1) := by
    have hB : (hessenbergMat d 0).charpoly = ∏ i : Fin (m + 1), (X - C (d i)) := by
      rw [hessenbergMat_charpoly]; simp
    have htr : (∏ i : Fin (m + 1), (X - C (d i))).coeff m = 0 := by
      have h1 := Matrix.trace_eq_neg_charpoly_coeff (hessenbergMat d 0)
      rw [hB, Fintype.card_fin, Nat.add_sub_cancel, Matrix.trace, hessenbergMat_diag, hd] at h1
      exact neg_eq_zero.mp h1.symm
    have hdeg : (∏ i : Fin (m + 1), (X - C (d i))).natDegree = m + 1 := by
      rw [← hB, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hmon : (∏ i : Fin (m + 1), (X - C (d i))).Monic :=
      monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
    have hcoeff : ∀ r, m ≤ r →
        ((∏ i : Fin (m + 1), (X - C (d i))) - X ^ (m + 1)).coeff r = 0 := by
      intro r hr
      rw [coeff_sub, coeff_X_pow]
      rcases Nat.lt_trichotomy r (m + 1) with h | h | h
      · obtain rfl : r = m := by omega
        rw [htr, ite_eq_right (by omega), sub_zero]
      · subst h
        rw [ite_eq_left rfl]
        have := hmon.coeff_natDegree
        rw [hdeg] at this
        rw [this, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), ite_eq_right (by omega), sub_zero]
    cases m with
    | zero =>
      refine ⟨0, ?_⟩
      have h0 : (∏ i : Fin (0 + 1), (X - C (d i))) - X ^ (0 + 1) = 0 := by
        ext r
        rw [hcoeff r (Nat.zero_le r), coeff_zero]
      rw [h0]
      simp
    | succ m =>
      have hP : (∏ i : Fin (m + 1 + 1), (X - C (d i))) - X ^ (m + 1 + 1) = 0 ∨
          ((∏ i : Fin (m + 1 + 1), (X - C (d i))) - X ^ (m + 1 + 1)).natDegree ≤ m := by
        right
        rw [natDegree_le_iff_coeff_eq_zero]
        exact fun r hr => hcoeff r hr
      obtain ⟨c, -, hc⟩ := exists_coeffs_suffixProd d m le_rfl _ hP
      exact ⟨c, hc.symm⟩
  obtain ⟨c, hc⟩ := hex
  refine ⟨c, (hiff c).mpr hc, fun c' hc' => ?_⟩
  exact suffixProd_coeffs_unique d c' c (((hiff c').mp hc').trans hc.symm)

/-! ### The character sum -/

/-- The sum of `ψ (tr (M A))` over the nilpotent matrices `A` does not change when `M` is
conjugated by an invertible matrix `g`. -/
theorem sum_nilpotent_addChar_conj {K : Type*} [Field K] [Fintype K] (ψ : AddChar K ℂ) {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) K)ˣ) (M : Matrix (Fin n) (Fin n) K) :
    open Classical in
    ∑ A : Matrix (Fin n) (Fin n) K with A ^ n = 0,
        ψ (Matrix.trace ((g : Matrix (Fin n) (Fin n) K) * M *
          (↑g⁻¹ : Matrix (Fin n) (Fin n) K) * A)) =
      ∑ A : Matrix (Fin n) (Fin n) K with A ^ n = 0, ψ (Matrix.trace (M * A)) := by
  classical
  refine Finset.sum_bij' (fun A _ => (↑g⁻¹ : Matrix (Fin n) (Fin n) K) * A *
      (g : Matrix (Fin n) (Fin n) K))
    (fun A _ => (g : Matrix (Fin n) (Fin n) K) * A * (↑g⁻¹ : Matrix (Fin n) (Fin n) K))
    ?_ ?_ ?_ ?_ ?_
  · intro A hA
    have hA' := (Finset.mem_filter.mp hA).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Units.conj_pow', hA', mul_zero, zero_mul]
  · intro A hA
    have hA' := (Finset.mem_filter.mp hA).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Units.conj_pow, hA', mul_zero, zero_mul]
  · intro A _
    simp [mul_assoc]
  · intro A _
    simp [mul_assoc]
  · intro A _
    congr 1
    calc Matrix.trace ((g : Matrix (Fin n) (Fin n) K) * M *
            (↑g⁻¹ : Matrix (Fin n) (Fin n) K) * A)
        = Matrix.trace ((g : Matrix (Fin n) (Fin n) K) *
            (M * ((↑g⁻¹ : Matrix (Fin n) (Fin n) K) * A))) := by simp only [mul_assoc]
      _ = Matrix.trace (M * ((↑g⁻¹ : Matrix (Fin n) (Fin n) K) * A) *
            (g : Matrix (Fin n) (Fin n) K)) :=
          Matrix.trace_mul_comm _ _
      _ = Matrix.trace (M * ((↑g⁻¹ : Matrix (Fin n) (Fin n) K) * A *
            (g : Matrix (Fin n) (Fin n) K))) := by
          simp only [mul_assoc]

/-! ### Two facts about the polynomials -/

/-- `c_4(X) = (X - 1)^3 (X^3 + 3 X^2 + 6 X + 6)`. -/
lemma connGraphPoly_four_factored :
    connGraphPoly 4 = (X - 1) ^ 3 * (X ^ 3 + 3 * X ^ 2 + 6 * X + 6) := by
  rw [connGraphPoly_four]; ring

/-- The largest number of blocks of a `d`-zero-sum set partition is `n` exactly for `d = 0`. -/
theorem maxZeroSumParts_eq_iff {K : Type*} [AddCommMonoid K] {n : ℕ} (d : Fin n → K) :
    maxZeroSumParts d = n ↔ d = 0 := by
  classical
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Subsingleton.elim _ _
    have hne : (Finset.univ.filter fun σ : Finpartition (Finset.univ : Finset (Fin n)) =>
        IsZeroSumPartition d σ).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : maxZeroSumParts d = 0 := by
        unfold maxZeroSumParts
        convert Finset.sup_empty
      omega
    obtain ⟨σ, hσ, hmax⟩ := Finset.exists_mem_eq_sup _ hne
      (fun σ : Finpartition (Finset.univ : Finset (Fin n)) => σ.parts.card)
    have hcard : σ.parts.card = n := by
      rw [← hmax]
      refine Eq.trans ?_ h
      unfold maxZeroSumParts
      congr!
    have hzero := (Finset.mem_filter.mp hσ).2
    have hle : ∀ C ∈ σ.parts, 1 ≤ C.card :=
      fun C hC => Finset.card_pos.mpr (σ.nonempty_of_mem_parts hC)
    have hsum : ∑ _C ∈ σ.parts, 1 = ∑ C ∈ σ.parts, C.card := by
      rw [σ.sum_card_parts]
      simp [hcard]
    have hone := (Finset.sum_eq_sum_iff_of_le hle).mp hsum
    ext i
    obtain ⟨C, hC, hiC⟩ := σ.exists_mem (Finset.mem_univ i)
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (hone C hC).symm
    have hz := hzero _ hC
    rw [Finset.sum_singleton] at hz
    rw [Finset.mem_singleton.mp hiC, hz, Pi.zero_apply]
  · rintro rfl
    apply le_antisymm
    · unfold maxZeroSumParts
      refine Finset.sup_le fun σ _ => ?_
      simpa using σ.card_parts_le_card
    · have hbot : IsZeroSumPartition (0 : Fin n → K)
          (⊥ : Finpartition (Finset.univ : Finset (Fin n))) := by
        intro C _
        simp
      have h1 := Finset.le_sup
        (f := fun σ : Finpartition (Finset.univ : Finset (Fin n)) => σ.parts.card)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbot⟩)
      have h2 : (⊥ : Finpartition (Finset.univ : Finset (Fin n))).parts.card = n := by
        rw [Finpartition.parts_bot, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      unfold maxZeroSumParts
      calc n = (⊥ : Finpartition (Finset.univ : Finset (Fin n))).parts.card := h2.symm
        _ ≤ _ := h1
        _ = _ := by congr!

/-! ### The support graph

The support graph of `A` joins distinct `i` and `j` when `A i j ≠ 0` or `A j i ≠ 0`. -/

/-- The entry of `A` between two connected components of its support graph is zero. -/
lemma apply_eq_zero_of_component_ne {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    {i j : Fin n}
    (h : (SimpleGraph.fromRel fun i j => A i j ≠ 0).connectedComponentMk i ≠
      (SimpleGraph.fromRel fun i j => A i j ≠ 0).connectedComponentMk j) : A i j = 0 := by
  by_contra hA
  apply h
  apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
  rw [SimpleGraph.fromRel_adj]
  exact ⟨fun hij => h (by rw [hij]), Or.inl hA⟩

/-- A diagonal matrix `t` fixes `A` under conjugation exactly when `t` is constant on each connected
component of the support graph of `A`. -/
theorem torusAct_eq_self_iff_reachable {K : Type*} [Field K] {n : ℕ} (t : Fin n → Kˣ)
    (A : Matrix (Fin n) (Fin n) K) :
    torusAct t A = A ↔
      ∀ i j, (SimpleGraph.fromRel fun i j => A i j ≠ 0).Reachable i j → t i = t j := by
  constructor
  · intro h
    have hz : ∀ i j, A i j ≠ 0 → t i = t j := by
      intro i j hA
      have h1 := congrFun (congrFun h i) j
      rw [torusAct_apply] at h1
      have h2 : (t i : K) * A i j = A i j * t j := by
        have := congrArg (· * (t j : K)) h1
        simpa [mul_assoc] using this
      rw [mul_comm] at h2
      exact Units.ext (mul_left_cancel₀ hA h2)
    rintro i j ⟨p⟩
    induction p with
    | nil => rfl
    | cons hadj _ ih =>
      rw [SimpleGraph.fromRel_adj] at hadj
      rcases hadj.2 with h1 | h1
      · exact (hz _ _ h1).trans ih
      · exact (hz _ _ h1).symm.trans ih
  · intro h
    ext i j
    rw [torusAct_apply]
    by_cases hA : A i j = 0
    · simp [hA]
    · have hij : t i = t j := by
        apply h
        apply SimpleGraph.ConnectedComponent.exact
        by_contra hne
        exact hA (apply_eq_zero_of_component_ne A hne)
      rw [hij]
      field_simp

/-- The diagonal entries of a nilpotent matrix sum to zero over each connected component of its
support graph. -/
theorem sum_diag_component_eq_zero {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (hA : A ^ n = 0) (c : (SimpleGraph.fromRel fun i j => A i j ≠ 0).ConnectedComponent) :
    open Classical in
    ∑ i with (SimpleGraph.fromRel fun i j => A i j ≠ 0).connectedComponentMk i = c, A i i = 0 := by
  classical
  let P : Matrix (Fin n) (Fin n) K := Matrix.diagonal fun i =>
    if (SimpleGraph.fromRel fun i j => A i j ≠ 0).connectedComponentMk i = c then 1 else 0
  have hcomm : Commute P A := by
    change P * A = A * P
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hij : (SimpleGraph.fromRel fun i j => A i j ≠ 0).connectedComponentMk i =
        (SimpleGraph.fromRel fun i j => A i j ≠ 0).connectedComponentMk j
    · rw [hij, mul_comm]
    · rw [apply_eq_zero_of_component_ne A hij]; simp
  have hnil : IsNilpotent (P * A) := hcomm.isNilpotent_mul_left ⟨n, hA⟩
  have htr : Matrix.trace (P * A) = 0 := (Matrix.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  refine Eq.trans ?_ htr
  rw [Matrix.trace, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.diagonal_mul]
  split_ifs <;> simp

/-- For `n ≥ 1` and a generic diagonal `d`, the support graph of every nilpotent matrix with
diagonal `d` is connected. -/
theorem supportGraph_connected {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) (d : Fin n → K)
    (hg : IsGenericDiag d) (A : Matrix (Fin n) (Fin n) K) (hA : A ^ n = 0)
    (hdiag : Matrix.diag A = d) : (SimpleGraph.fromRel fun i j => A i j ≠ 0).Connected := by
  classical
  have hpre : (SimpleGraph.fromRel fun i j => A i j ≠ 0).Preconnected := by
    intro i j
    let S : Finset (Fin n) := Finset.univ.filter fun k =>
      (SimpleGraph.fromRel fun i j => A i j ≠ 0).connectedComponentMk k =
        (SimpleGraph.fromRel fun i j => A i j ≠ 0).connectedComponentMk i
    have hsum : ∑ k ∈ S, d k = 0 := by
      rw [← hdiag]
      exact sum_diag_component_eq_zero A hA _
    have hS : S = Finset.univ := by
      by_contra hne
      exact hg.2 S ⟨i, by simp [S]⟩ hne hsum
    have hj : j ∈ S := hS ▸ Finset.mem_univ j
    exact (SimpleGraph.ConnectedComponent.exact (Finset.mem_filter.mp hj).2).symm
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact { preconnected := hpre }

/-! ### Diagonals compatible with a graph -/

/-- For a graph `G` on `n` vertices with `r` connected components, `q^(n - r)` diagonals over the
field with `q` elements have sum zero on every component of `G`. -/
theorem card_diagonals_zero_on_components (K : Type*) [Field K] [Fintype K] {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    open Classical in
    Nat.card {d : Fin n → K //
        ∀ c : G.ConnectedComponent, (∑ i with G.connectedComponentMk i = c, d i) = 0} =
      Fintype.card K ^ (n - Fintype.card G.ConnectedComponent) := by
  classical
  let f : (Fin n → K) →ₗ[K] (G.ConnectedComponent → K) :=
    { toFun := fun d c => ∑ i with G.connectedComponentMk i = c, d i
      map_add' := fun a b => by ext c; simp [Finset.sum_add_distrib]
      map_smul' := fun a b => by ext c; simp [Finset.mul_sum] }
  have hf : Function.Surjective f := by
    intro y
    choose r hr using fun c : G.ConnectedComponent => c.exists_rep
    refine ⟨fun i => if i = r (G.connectedComponentMk i) then y (G.connectedComponentMk i) else 0,
      ?_⟩
    ext c
    change ∑ i with G.connectedComponentMk i = c, _ = y c
    have hrc : G.connectedComponentMk (r c) = c := hr c
    rw [Finset.sum_eq_single (r c)]
    · rw [hrc, ite_eq_left rfl]
    · intro i hi hne
      rw [(Finset.mem_filter.mp hi).2, ite_eq_right hne]
    · intro hnot
      exact (hnot (by simp [hrc])).elim
  have hker : Module.finrank K (LinearMap.ker f) = n - Fintype.card G.ConnectedComponent := by
    have h1 := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hf, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fin_fun] at h1
    omega
  have hcongr : Nat.card {d : Fin n → K //
        ∀ c : G.ConnectedComponent, (∑ i with G.connectedComponentMk i = c, d i) = 0} =
      Nat.card (LinearMap.ker f) := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun d => ?_)
    rw [LinearMap.mem_ker]
    exact ⟨fun h => funext h, fun h c => congrFun h c⟩
  rw [hcongr, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K), hker]

end NilpotentMatricesPrescribedDiagonalCount
