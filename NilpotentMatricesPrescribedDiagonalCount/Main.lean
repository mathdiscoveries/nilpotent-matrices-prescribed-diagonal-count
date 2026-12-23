/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NilpotentMatricesPrescribedDiagonalCount.Defs
public import NilpotentMatricesPrescribedDiagonalCount.FineHerstein
public import NilpotentMatricesPrescribedDiagonalCount.Hessenberg
public import NilpotentMatricesPrescribedDiagonalCount.ParabolicFourier
public import NilpotentMatricesPrescribedDiagonalCount.GraphTreeInversion
public import NilpotentMatricesPrescribedDiagonalCount.PolyInvariants

/-!
# Remaining Main Consequences (B1 and C1)

Pure-kernel Lean 4 proofs (`0 sorry`, `0 native_decide`, standard 3 axioms):
- `generic_diag_formula` (B1)
- `prescribed_diag_subset_invariance` (C1a)
- `prescribed_diag_le_zeroDiag` (C1b)
- `prescribed_diag_sum_total` (C1c)
-/

@[expose] public section

set_option autoImplicit false

namespace NilpotentMatricesPrescribedDiagonalCount

open Polynomial

/-- **(B1) Generic-diagonal formula,** for `n ≥ 1` and generic `d`:
`N(d) = q^(C(n-1, 2)) * (q - 1)^(n - 1) * J_n(q)`. -/
theorem generic_diag_formula (K : Type*) [Field K] [Fintype K]
    {n : ℕ} (hn : 1 ≤ n) (d : Fin n → K) (hg : IsGenericDiag d) :
    (prescribedDiagNilpotentCount K d : ℤ) =
      (Fintype.card K : ℤ) ^ Nat.choose (n - 1) 2 *
        ((Fintype.card K : ℤ) - 1) ^ (n - 1) *
        (treeInversionPoly n).eval (Fintype.card K : ℤ) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [prescribed_diag_set_partition_formula K hn d]
  unfold prescribedDiagPoly
  let σ0 : Finpartition (Finset.univ : Finset (Fin n)) := Finpartition.indiscrete Finset.univ_nonempty.ne_empty
  have hfilt : (Finset.univ.filter fun σ : Finpartition (Finset.univ : Finset (Fin n)) =>
      IsZeroSumPartition d σ) = {σ0} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hσ
      ext C
      simp only [σ0, Finpartition.indiscrete_parts, Finset.mem_singleton]
      constructor
      · intro hC
        have hne : C.Nonempty := σ.nonempty_of_mem_parts hC
        by_contra hne_univ
        exact hg.2 C hne hne_univ (hσ C hC)
      · rintro rfl
        have hne : σ.parts.Nonempty := σ.parts_nonempty Finset.univ_nonempty.ne_empty
        obtain ⟨D, hD⟩ := hne
        have hDeq : D = Finset.univ := by
          by_contra hne_univ
          exact hg.2 D (σ.nonempty_of_mem_parts hD) hne_univ (hσ D hD)
        exact hDeq ▸ hD
    · rintro rfl C hC
      rw [Finpartition.indiscrete_parts, Finset.mem_singleton] at hC
      subst hC
      exact hg.1
  rw [hfilt, Finset.sum_singleton]
  simp only [σ0, Finpartition.indiscrete_parts, Finset.card_singleton, Nat.sub_self, pow_zero,
    one_mul, Finset.prod_singleton, Finset.card_univ, Fintype.card_fin]
  rw [connGraphPoly_eq_treeInversionPoly hn]
  simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, mul_assoc]

/-- **(C1a) Zero-sum subset invariance:** for `n ≥ 1`, `N(d)` depends on `d` solely through its
family of zero-sum subsets and `|K|`. -/
theorem prescribed_diag_subset_invariance {K₁ K₂ : Type*} [Field K₁] [Fintype K₁]
    [Field K₂] [Fintype K₂] {n : ℕ} (hn : 1 ≤ n)
    (d₁ : Fin n → K₁) (d₂ : Fin n → K₂)
    (hcard : Fintype.card K₁ = Fintype.card K₂)
    (hzero : ∀ S : Finset (Fin n), (∑ i ∈ S, d₁ i = 0) ↔ (∑ i ∈ S, d₂ i = 0)) :
    prescribedDiagNilpotentCount K₁ d₁ = prescribedDiagNilpotentCount K₂ d₂ := by
  classical
  have hZ : (prescribedDiagNilpotentCount K₁ d₁ : ℤ) = (prescribedDiagNilpotentCount K₂ d₂ : ℤ) := by
    rw [prescribed_diag_set_partition_formula K₁ hn d₁,
      prescribed_diag_set_partition_formula K₂ hn d₂, hcard]
    congr 1
    unfold prescribedDiagPoly
    have hfilt : (Finset.univ.filter fun σ : Finpartition (Finset.univ : Finset (Fin n)) =>
        IsZeroSumPartition d₁ σ) =
      (Finset.univ.filter fun σ : Finpartition (Finset.univ : Finset (Fin n)) =>
        IsZeroSumPartition d₂ σ) := by
      ext σ
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, IsZeroSumPartition]
      exact ⟨fun h C hC => (hzero C).mp (h C hC), fun h C hC => (hzero C).mpr (h C hC)⟩
    rw [hfilt]
  exact_mod_cast hZ

/-- Helper: `(connGraphPoly m).eval (q : ℤ) > 0` for every `m ≥ 1` and `q ≥ 2`. -/
lemma connGraphPoly_eval_pos {m : ℕ} (hm : 1 ≤ m) {q : ℕ} (hq : 2 ≤ q) :
    0 < (connGraphPoly m).eval (q : ℤ) := by
  classical
  unfold connGraphPoly
  rw [Polynomial.eval_finsetSum]
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have htop_conn : (⊤ : SimpleGraph (Fin m)).Connected :=
    SimpleGraph.Connected.mk fun u v => by
      by_cases h : u = v
      · subst h; exact SimpleGraph.Reachable.refl u
      · exact SimpleGraph.Adj.reachable (show (⊤ : SimpleGraph (Fin m)).Adj u v from h)
  have htop_mem : (⊤ : SimpleGraph (Fin m)) ∈
      (Finset.univ.filter fun G : SimpleGraph (Fin m) => G.Connected) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, htop_conn⟩
  have hpos_term : ∀ G : SimpleGraph (Fin m),
      0 < Polynomial.eval (q : ℤ) ((X - 1 : Polynomial ℤ) ^ G.edgeFinset.card) := by
    intro G
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    exact pow_pos (by omega) _
  exact Finset.sum_pos' (fun G _ => le_of_lt (hpos_term G)) ⟨⊤, htop_mem, hpos_term ⊤⟩

/-- **(C1b) Extremality of `d = 0`:** for `n ≥ 2` and any `d`, `N(d) ≤ Z_n(q)`,
with equality iff `d = 0`. -/
theorem prescribed_diag_le_zeroDiag (K : Type*) [Field K] [Fintype K]
    {n : ℕ} (hn : 2 ≤ n) (d : Fin n → K) :
    prescribedDiagNilpotentCount K d ≤ zeroDiagNilpotentCount K n ∧
      (prescribedDiagNilpotentCount K d = zeroDiagNilpotentCount K n ↔ d = 0) := by
  classical
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hterm_pos : ∀ σ : Finpartition (Finset.univ : Finset (Fin n)),
      0 < ((Fintype.card K : ℤ) ^ Nat.choose (n - 1) 2) *
        (((Fintype.card K : ℤ) ^ (σ.parts.card - 1)) *
          ∏ C ∈ σ.parts, (connGraphPoly C.card).eval (Fintype.card K : ℤ)) := by
    intro σ
    apply mul_pos (pow_pos (by omega) _)
    apply mul_pos (pow_pos (by omega) _)
    exact Finset.prod_pos fun C hC =>
      connGraphPoly_eval_pos (σ.nonempty_of_mem_parts hC).card_pos hq2
  let f : Finpartition (Finset.univ : Finset (Fin n)) → ℤ := fun σ =>
    ((Fintype.card K : ℤ) ^ Nat.choose (n - 1) 2) *
      (((Fintype.card K : ℤ) ^ (σ.parts.card - 1)) *
        ∏ C ∈ σ.parts, (connGraphPoly C.card).eval (Fintype.card K : ℤ))
  have hNd : (prescribedDiagNilpotentCount K d : ℤ) =
      ∑ σ ∈ Finset.univ.filter (fun σ => IsZeroSumPartition d σ), f σ := by
    rw [prescribed_diag_set_partition_formula K (by omega) d]
    unfold prescribedDiagPoly
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_prod, Finset.mul_sum, f]
  have hZn : (zeroDiagNilpotentCount K n : ℤ) =
      ∑ σ : Finpartition (Finset.univ : Finset (Fin n)), f σ := by
    rw [zeroDiagNilpotentCount_eq_eval K (by omega)]
    unfold zeroDiagPoly
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_prod, Finset.mul_sum, f]
  have hleZ : (prescribedDiagNilpotentCount K d : ℤ) ≤ (zeroDiagNilpotentCount K n : ℤ) := by
    rw [hNd, hZn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun σ _ _ => le_of_lt (hterm_pos σ))
  refine ⟨by exact_mod_cast hleZ, ?_⟩
  constructor
  · intro heq
    have hZeq : (prescribedDiagNilpotentCount K d : ℤ) = (zeroDiagNilpotentCount K n : ℤ) := by
      exact_mod_cast heq
    rw [hNd, hZn] at hZeq
    -- Every partition must lie in the zero-sum filter, in particular the discrete partition!
    by_contra hdne
    let σDisc : Finpartition (Finset.univ : Finset (Fin n)) := ⊥
    have hnot : σDisc ∉ Finset.univ.filter (fun σ => IsZeroSumPartition d σ) := by
      rw [Finset.mem_filter]
      rintro ⟨_, hσ⟩
      apply hdne
      ext i
      have hi : ({i} : Finset (Fin n)) ∈ σDisc.parts := by
        rw [Finpartition.mem_bot_iff]
        exact ⟨i, Finset.mem_univ i, rfl⟩
      simpa using hσ {i} hi
    have hlt : (∑ σ ∈ Finset.univ.filter (fun σ => IsZeroSumPartition d σ), f σ) <
        ∑ σ : Finpartition (Finset.univ : Finset (Fin n)), f σ := by
      have hsub : Finset.univ.filter (fun σ => IsZeroSumPartition d σ) ⊆ Finset.univ.erase σDisc := by
        intro σ hσ
        exact Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hσ), Finset.mem_univ σ⟩
      have h1 : (∑ σ ∈ Finset.univ.filter (fun σ => IsZeroSumPartition d σ), f σ) ≤
          ∑ σ ∈ Finset.univ.erase σDisc, f σ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun σ _ _ => le_of_lt (hterm_pos σ))
      have h2 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ σDisc)
      have hpos := hterm_pos σDisc
      linarith
    exact lt_irrefl _ (hZeq ▸ hlt)
  · rintro rfl
    rfl

/-- **(C1c) Total sum over all diagonals recovers Fine–Herstein:** `∑_d N(d) = q^(n^2 - n)`. -/
theorem prescribed_diag_sum_total (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    ∑ d : Fin n → K, prescribedDiagNilpotentCount K d = (Fintype.card K) ^ (n * n - n) := by
  classical
  rw [← fine_herstein_count K n]
  unfold nilpotentCount prescribedDiagNilpotentCount
  have hcard_nilp : ∀ {i : Fintype {A : Matrix (Fin n) (Fin n) K // A ^ n = 0}},
      @Fintype.card _ i = Nat.card {A : Matrix (Fin n) (Fin n) K // A ^ n = 0} :=
    fun {i} => (@Nat.card_eq_fintype_card _ i).symm
  have hcard_diag : ∀ (d : Fin n → K)
      {i : Fintype {A : Matrix (Fin n) (Fin n) K // A ^ n = 0 ∧ Matrix.diag A = d}},
      @Fintype.card _ i =
        Nat.card {A : Matrix (Fin n) (Fin n) K // A ^ n = 0 ∧ Matrix.diag A = d} :=
    fun _ {i} => (@Nat.card_eq_fintype_card _ i).symm
  have hcard_sub : ∀ (d : Fin n → K)
      {i : Fintype {A : {A : Matrix (Fin n) (Fin n) K // A ^ n = 0} // Matrix.diag A.1 = d}},
      @Fintype.card _ i =
        Nat.card {A : {A : Matrix (Fin n) (Fin n) K // A ^ n = 0} // Matrix.diag A.1 = d} :=
    fun _ {i} => (@Nat.card_eq_fintype_card _ i).symm
  rw [hcard_nilp]
  have hfib : Nat.card {A : Matrix (Fin n) (Fin n) K // A ^ n = 0} =
      ∑ d : Fin n → K,
        (Finset.univ.filter fun A : {A : Matrix (Fin n) (Fin n) K // A ^ n = 0} =>
          Matrix.diag A.1 = d).card := by
    rw [Nat.card_eq_fintype_card]
    have h := Finset.sum_card_fiberwise_eq_card_filter
      (s := (Finset.univ : Finset {A : Matrix (Fin n) (Fin n) K // A ^ n = 0}))
      (t := (Finset.univ : Finset (Fin n → K)))
      (g := fun A => Matrix.diag A.1)
    simpa using h.symm
  rw [hfib]
  apply Finset.sum_congr rfl
  intro d _
  rw [hcard_diag d,
    ← Fintype.card_subtype (fun A : {A : Matrix (Fin n) (Fin n) K // A ^ n = 0} =>
      Matrix.diag A.1 = d),
    hcard_sub d]
  let e : {A : Matrix (Fin n) (Fin n) K // A ^ n = 0 ∧ Matrix.diag A = d} ≃
      {A : {A : Matrix (Fin n) (Fin n) K // A ^ n = 0} // Matrix.diag A.1 = d} :=
    { toFun := fun ⟨A, hAn, hd⟩ => ⟨⟨A, hAn⟩, hd⟩
      invFun := fun ⟨⟨A, hAn⟩, hd⟩ => ⟨A, hAn, hd⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

end NilpotentMatricesPrescribedDiagonalCount
