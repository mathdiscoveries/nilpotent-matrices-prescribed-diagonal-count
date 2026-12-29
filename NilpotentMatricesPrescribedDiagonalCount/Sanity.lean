/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NilpotentMatricesPrescribedDiagonalCount
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases

/-!
# Sanity checks on `NilpotentMatricesPrescribedDiagonalCount.Defs`

Affirmative and negative unit tests for every non-`Sort` definition in `Challenge.lean`
and hypothesis-satisfiability witnesses for hypothesis-bearing theorems, using strictly
`{propext, Classical.choice, Quot.sound}` (`0 sorry`, `0 native_decide`).
-/

@[expose] public section

set_option autoImplicit false

namespace NilpotentMatricesPrescribedDiagonalCount.Sanity

open Polynomial

/-! ### 1. `nilpotentCount`, `prescribedDiagNilpotentCount`, `zeroDiagNilpotentCount` -/

/-- Over `ZMod 2`, the unique `1 × 1` nilpotent matrix is `0`, so `nilpotentCount (ZMod 2) 1 = 1`. -/
theorem nilpotentCount_zmod2_one : nilpotentCount (ZMod 2) 1 = 1 := by
  unfold nilpotentCount
  have hc : ∀ {α : Type} {inst : Fintype α}, @Fintype.card α inst = Nat.card α :=
    fun {α} {inst} => (@Nat.card_eq_fintype_card α inst).symm
  rw [hc]
  have : Unique {A : Matrix (Fin 1) (Fin 1) (ZMod 2) // A ^ 1 = 0} :=
    { default := ⟨0, by simp⟩
      uniq := by
        rintro ⟨A, hA⟩
        ext i j
        have hA0 : A = 0 := by simpa using hA
        simp [hA0] }
  exact Nat.card_unique

/-- Over `ZMod 2`, `1 × 1` matrix with diagonal `![1]` is not nilpotent, so count is `0`. -/
theorem prescribedDiagNilpotentCount_zmod2_one_nonzero :
    prescribedDiagNilpotentCount (ZMod 2) (![(1 : ZMod 2)]) = 0 := by
  unfold prescribedDiagNilpotentCount
  have hc : ∀ {α : Type} {inst : Fintype α}, @Fintype.card α inst = Nat.card α :=
    fun {α} {inst} => (@Nat.card_eq_fintype_card α inst).symm
  rw [hc]
  have : IsEmpty {A : Matrix (Fin 1) (Fin 1) (ZMod 2) //
      A ^ 1 = 0 ∧ Matrix.diag A = ![(1 : ZMod 2)]} :=
    ⟨fun ⟨A, hA, hd⟩ => by
      have h0 : A = 0 := by simpa using hA
      have h1 : Matrix.diag A 0 = 1 := congrFun hd 0
      simp [h0, Matrix.diag] at h1⟩
  exact Nat.card_of_isEmpty

/-- Over `ZMod 2`, `zeroDiagNilpotentCount (ZMod 2) 1 = 1`. -/
theorem zeroDiagNilpotentCount_zmod2_one : zeroDiagNilpotentCount (ZMod 2) 1 = 1 := by
  unfold zeroDiagNilpotentCount prescribedDiagNilpotentCount
  have hc : ∀ {α : Type} {inst : Fintype α}, @Fintype.card α inst = Nat.card α :=
    fun {α} {inst} => (@Nat.card_eq_fintype_card α inst).symm
  rw [hc]
  have : Unique {A : Matrix (Fin 1) (Fin 1) (ZMod 2) //
      A ^ 1 = 0 ∧ Matrix.diag A = fun _ => (0 : ZMod 2)} :=
    { default := ⟨0, by simp, by ext i; simp [Matrix.diag]⟩
      uniq := by
        rintro ⟨A, hA, _⟩
        ext i j
        have hA0 : A = 0 := by simpa using hA
        simp [hA0] }
  exact Nat.card_unique

/-- Affirmative witness for `n = 2`, `d = ![1, 1]` over `ZMod 2`: `[[1, 1], [1, 1]]` shows
`prescribedDiagNilpotentCount (ZMod 2) ![1, 1] ≥ 1`. -/
theorem prescribedDiagNilpotentCount_zmod2_two_ones_pos :
    1 ≤ prescribedDiagNilpotentCount (ZMod 2) (![(1 : ZMod 2), 1]) := by
  unfold prescribedDiagNilpotentCount
  have hc : ∀ {α : Type} {inst : Fintype α}, @Fintype.card α inst = Nat.card α :=
    fun {α} {inst} => (@Nat.card_eq_fintype_card α inst).symm
  rw [hc]
  have hne : Nonempty {A : Matrix (Fin 2) (Fin 2) (ZMod 2) //
      A ^ 2 = 0 ∧ Matrix.diag A = ![(1 : ZMod 2), 1]} := by
    refine ⟨⟨!![(1 : ZMod 2), 1; 1, 1], ?_, ?_⟩⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
      all_goals decide
    · ext i
      fin_cases i <;> simp [Matrix.diag]
  exact Nat.card_pos_iff.mpr ⟨hne, inferInstance⟩

/-- Negative test: the identity matrix in `M_2(ZMod 2)` is not nilpotent, so `nilpotentCount (ZMod 2) 2 < 16`. -/
theorem nilpotentCount_zmod2_two_lt_sixteen :
    nilpotentCount (ZMod 2) 2 < Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  unfold nilpotentCount
  have h1 : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ^ 2 ≠ 0 := by
    intro h
    have h00 : ((1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ^ 2) 0 0 = 0 := by
      rw [h]; rfl
    simp at h00
  rw [Fintype.card_subtype]
  apply Finset.card_lt_card
  rw [Finset.ssubset_univ_iff]
  intro heq
  have hmem : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∈
      Finset.univ.filter fun A : Matrix (Fin 2) (Fin 2) (ZMod 2) => A ^ 2 = 0 := by
    rw [heq]; exact Finset.mem_univ _
  exact h1 (Finset.mem_filter.mp hmem).2

/-! ### 2. `distinctPairs` -/

/-- For `t = ![0, 0, 1] : Fin 3 → ZMod 2`, the only pairs with `i < j` and `t i ≠ t j`
are `(0, 2)` and `(1, 2)`. -/
theorem distinctPairs_example : distinctPairs (![(0 : ZMod 2), 0, 1]) = 2 := by
  unfold distinctPairs
  have hcard : ({((0 : Fin 3), (2 : Fin 3)), (1, 2)} : Finset (Fin 3 × Fin 3)).card = 2 := by
    decide
  refine Eq.trans ?_ hcard
  congr 1
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp

/-- Constant diagonal has `0` distinct pairs. -/
theorem distinctPairs_const_zero : distinctPairs (fun _ : Fin 3 => (0 : ZMod 2)) = 0 := by
  unfold distinctPairs
  simp

/-! ### 3. `connGraphPoly` -/

/-- `connGraphPoly 0 = 0` (the empty graph on `Fin 0` is not `Connected`). -/
theorem connGraphPoly_zero : connGraphPoly 0 = 0 := by
  unfold connGraphPoly
  classical
  apply Finset.sum_eq_zero
  intro G hG
  rw [Finset.mem_filter] at hG
  exact absurd hG.2.nonempty (not_nonempty_iff.mpr inferInstance)

/-- `connGraphPoly 1 = 1` (the unique graph on `Fin 1` is connected with `0` edges). -/
theorem connGraphPoly_one_sanity : connGraphPoly 1 = 1 := by
  unfold connGraphPoly
  classical
  have hconn : (⊥ : SimpleGraph (Fin 1)).Connected :=
    SimpleGraph.Connected.mk fun u v => by
      rw [Subsingleton.elim u v]
  have hfilt : (Finset.univ.filter fun G : SimpleGraph (Fin 1) => G.Connected) = {⊥} := by
    ext G
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; ext u v; simp [Subsingleton.elim u v]
    · rintro rfl; exact hconn
  rw [hfilt, Finset.sum_singleton]
  have hedge : ∀ (inst : Fintype (⊥ : SimpleGraph (Fin 1)).edgeSet),
      @SimpleGraph.edgeFinset _ ⊥ inst = ∅ := fun _ => by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      exact he
  rw [hedge]
  simp

/-! ### 4. `IsTreeInversion`, `treeInvCount`, `treeInversionPoly` -/

/-- Path `0 - 2 - 1` on `Fin 3`. -/
def path021 : SimpleGraph (Fin 3) :=
  SimpleGraph.fromEdgeSet {s(0, 2), s(2, 1)}

/-- Affirmative inversion check: in `0 - 2 - 1`, `(2, 1)` is a tree inversion. -/
theorem isTreeInversion_path021_yes :
    IsTreeInversion (by decide : 0 < 3) path021 2 1 := by
  refine ⟨by decide, by decide, ?_⟩
  have h02 : path021.Adj 0 2 := by
    simp [path021, SimpleGraph.fromEdgeSet_adj]
  have h21 : path021.Adj 2 1 := by
    simp [path021, SimpleGraph.fromEdgeSet_adj]
  refine ⟨SimpleGraph.Walk.cons h02 (SimpleGraph.Walk.cons h21 SimpleGraph.Walk.nil), ?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def]
    simp [SimpleGraph.Walk.support]
  · simp

/-- Negative inversion check: in `0 - 2 - 1`, `(1, 2)` is NOT an inversion (`¬ 2 < 1`). -/
theorem isTreeInversion_path021_no :
    ¬ IsTreeInversion (by decide : 0 < 3) path021 1 2 := by
  rintro ⟨_, hlt, _⟩
  exact absurd hlt (by decide)

/-- `treeInversionPoly 0 = 0`. -/
theorem treeInversionPoly_zero : treeInversionPoly 0 = 0 := rfl

/-- `treeInversionPoly 1 = 1` (the unique tree on `Fin 1` has `0` inversions). -/
theorem treeInversionPoly_one_sanity : treeInversionPoly 1 = 1 := by
  classical
  change (∑ T : SimpleGraph (Fin 1) with T.IsTree, X ^ treeInvCount (Nat.succ_pos 0) T) = 1
  have htree : (⊥ : SimpleGraph (Fin 1)).IsTree := SimpleGraph.IsTree.of_subsingleton
  have hfilt : (Finset.univ.filter fun T : SimpleGraph (Fin 1) => T.IsTree) = {⊥} := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; ext u v; simp [Subsingleton.elim u v]
    · rintro rfl; exact htree
  rw [hfilt, Finset.sum_singleton]
  have hinv : treeInvCount (Nat.succ_pos 0) (⊥ : SimpleGraph (Fin 1)) = 0 := by
    unfold treeInvCount
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨⟨v, u⟩, h⟩ => ?_⟩
    exact h.1 (by omega)
  simp [hinv]

/-! ### 5. `IsZeroSumPartition`, `prescribedDiagPoly`, `zeroDiagPoly`, `spanningSubgraphCount` -/

/-- Affirmative: the indiscrete (1-block) partition of `Fin 3` is zero-sum for `![1, 2, 0] : Fin 3 → ZMod 3`. -/
theorem isZeroSumPartition_indiscrete_yes :
    IsZeroSumPartition (![(1 : ZMod 3), 2, 0])
      (Finpartition.indiscrete (Finset.univ_nonempty.ne_empty : (Finset.univ : Finset (Fin 3)) ≠ ⊥)) := by
  intro C hC
  rw [Finpartition.indiscrete_parts, Finset.mem_singleton] at hC
  subst hC
  simp [Fin.sum_univ_three]
  decide

/-- Negative: the discrete partition of `Fin 3` is NOT zero-sum for `![1, 2, 0] : Fin 3 → ZMod 3`. -/
theorem isZeroSumPartition_discrete_no :
    ¬ IsZeroSumPartition (![(1 : ZMod 3), 2, 0])
      (⊥ : Finpartition (Finset.univ : Finset (Fin 3))) := by
  intro h
  have hmem : ({(0 : Fin 3)} : Finset (Fin 3)) ∈
      (⊥ : Finpartition (Finset.univ : Finset (Fin 3))).parts := by
    rw [Finpartition.mem_bot_iff]
    exact ⟨0, Finset.mem_univ 0, rfl⟩
  have h0 := h {(0 : Fin 3)} hmem
  simp at h0

/-- Negative boundary test: `prescribedDiagPoly` vanishes for nonzero-trace `![1, 0] : Fin 2 → ZMod 2`. -/
theorem prescribedDiagPoly_nonzero_trace_eq_zero :
    prescribedDiagPoly (![(1 : ZMod 2), 0]) = 0 := by
  unfold prescribedDiagPoly
  classical
  have hempty : (Finset.univ.filter fun σ : Finpartition (Finset.univ : Finset (Fin 2)) =>
      IsZeroSumPartition (![(1 : ZMod 2), 0]) σ) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro σ _ hσ
    have hsum : ∑ C ∈ σ.parts, ∑ i ∈ C, (![(1 : ZMod 2), 0]) i = 0 :=
      Finset.sum_eq_zero fun C hC => hσ C hC
    have hsup : σ.parts.biUnion id = (Finset.univ : Finset (Fin 2)) := by
      rw [← Finset.sup_eq_biUnion]
      exact σ.sup_parts
    have hbi : ∑ C ∈ σ.parts, ∑ i ∈ C, (![(1 : ZMod 2), 0]) i =
        ∑ i : Fin 2, (![(1 : ZMod 2), 0]) i := by
      calc ∑ C ∈ σ.parts, ∑ i ∈ C, (![(1 : ZMod 2), 0]) i
          = ∑ i ∈ σ.parts.biUnion id, (![(1 : ZMod 2), 0]) i := by
              rw [Finset.sum_biUnion (fun a ha b hb hab => σ.supIndep.pairwiseDisjoint ha hb hab)]
              rfl
        _ = ∑ i ∈ (Finset.univ : Finset (Fin 2)), (![(1 : ZMod 2), 0]) i := by
              rw [hsup]
    rw [hbi] at hsum
    simp [Fin.sum_univ_two] at hsum
  simp [hempty]

/-- `zeroDiagPoly 1 = 1`. -/
theorem zeroDiagPoly_one_sanity : zeroDiagPoly 1 = 1 := by
  unfold zeroDiagPoly
  let σ0 : Finpartition (Finset.univ : Finset (Fin 1)) :=
    Finpartition.indiscrete Finset.univ_nonempty.ne_empty
  have huniv : (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 1)))) = {σ0} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext C
    simp only [σ0, Finpartition.indiscrete_parts, Finset.mem_singleton]
    constructor
    · intro hC
      have hne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr (σ.ne_bot hC)
      ext x
      simp only [Finset.mem_univ, iff_true]
      rcases hne with ⟨y, hy⟩
      rwa [Subsingleton.elim x y]
    · rintro rfl
      have hne : σ.parts.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hsup := σ.sup_parts
        rw [hemp, Finset.sup_empty] at hsup
        exact Finset.univ_nonempty.ne_empty hsup.symm
      rcases hne with ⟨D, hD⟩
      have hDeq : D = Finset.univ := by
        have hDne : D.Nonempty := Finset.nonempty_iff_ne_empty.mpr (σ.ne_bot hD)
        ext x
        simp only [Finset.mem_univ, iff_true]
        rcases hDne with ⟨y, hy⟩
        rwa [Subsingleton.elim x y]
      exact hDeq ▸ hD
  rw [huniv, Finset.sum_singleton]
  have hc : connGraphPoly 1 = 1 := connGraphPoly_one_sanity
  simp [σ0, Finpartition.indiscrete_parts, hc]

/-- Affirmative & negative tests on `spanningSubgraphCount` at `n = 1` over `ZMod 2`. -/
theorem spanningSubgraphCount_zmod2_one_zero :
    spanningSubgraphCount (ZMod 2) (![(0 : ZMod 2)]) = 1 := by
  unfold spanningSubgraphCount
  classical
  have huniv : (Finset.univ : Finset (SimpleGraph (Fin 1))) = {⊥} := by
    ext G
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext u v
    simp [Subsingleton.elim u v]
  rw [huniv, Finset.sum_singleton]
  simp

theorem spanningSubgraphCount_zmod2_one_nonzero :
    spanningSubgraphCount (ZMod 2) (![(1 : ZMod 2)]) = 0 := by
  unfold spanningSubgraphCount
  classical
  have huniv : (Finset.univ : Finset (SimpleGraph (Fin 1))) = {⊥} := by
    ext G
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext u v
    simp [Subsingleton.elim u v]
  rw [huniv, Finset.sum_singleton]
  split_ifs with h
  · exfalso
    have h0 := h ((⊥ : SimpleGraph (Fin 1)).connectedComponentMk 0)
    have h1 : ∀ (p : Fin 1 → Prop) {inst : DecidablePred p}, p 0 →
        @Finset.filter (Fin 1) p inst Finset.univ = {(0 : Fin 1)} := fun p inst hp => by
      ext i
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp [Subsingleton.elim i 0, hp]
    rw [h1 (fun i => (⊥ : SimpleGraph (Fin 1)).connectedComponentMk i =
      (⊥ : SimpleGraph (Fin 1)).connectedComponentMk 0) rfl, Finset.sum_singleton] at h0
    simp at h0
  · rfl

/-! ### 6. `IsGenericDiag` (hypothesis-satisfiability witness + negative tests) -/

/-- Affirmative (char-3 equal-entry generic witness): `![1, 1, 1] : Fin 3 → ZMod 3` is generic. -/
theorem isGenericDiag_zmod3_ones : IsGenericDiag (![(1 : ZMod 3), 1, 1]) := by
  constructor
  · simp [Fin.sum_univ_three]; decide
  · intro S hne hne_univ
    have hcard : S.card = 1 ∨ S.card = 2 := by
      have hpos : 0 < S.card := hne.card_pos
      have hlt : S.card < 3 := by
        have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne_univ)
        simpa using this
      omega
    have hsum : ∑ i ∈ S, (![(1 : ZMod 3), 1, 1]) i = (S.card : ZMod 3) := by
      have h1 : ∀ i ∈ S, (![(1 : ZMod 3), 1, 1]) i = 1 := by
        intro i _; fin_cases i <;> rfl
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum]
    rcases hcard with h1 | h2
    · rw [h1]; decide
    · rw [h2]; decide

/-- Negative: `![0, 1, 2] : Fin 3 → ZMod 3` has trace `0` but is NOT generic (`{0}` sums to `0`). -/
theorem isGenericDiag_zmod3_012_no : ¬ IsGenericDiag (![(0 : ZMod 3), 1, 2]) := by
  rintro ⟨_, h⟩
  have h0 := h {0} (Finset.singleton_nonempty 0) (by decide)
  simp at h0

/-- Negative: `![1, 0, 0] : Fin 3 → ZMod 3` has nonzero trace, hence is NOT generic. -/
theorem isGenericDiag_zmod3_100_no : ¬ IsGenericDiag (![(1 : ZMod 3), 0, 0]) := by
  rintro ⟨hsum, _⟩
  simp [Fin.sum_univ_three] at hsum

/-! ### 7. Explicit `treeInvCount` tests and hypothesis-satisfiability witnesses for hypothesis-bearing theorems -/

/-- Affirmative `treeInvCount` test: `path021` on `Fin 3` has `treeInvCount ≥ 1`. -/
theorem treeInvCount_path021_pos :
    1 ≤ treeInvCount (by decide : 0 < 3) path021 := by
  unfold treeInvCount
  have hc : ∀ {α : Type} {inst : Fintype α}, @Fintype.card α inst = Nat.card α :=
    fun {α} {inst} => (@Nat.card_eq_fintype_card α inst).symm
  rw [hc]
  exact Nat.card_pos_iff.mpr ⟨⟨⟨(2, 1), isTreeInversion_path021_yes⟩⟩, inferInstance⟩

/-- Negative `treeInvCount` test: `⊥` on `Fin 1` has `treeInvCount = 0`. -/
theorem treeInvCount_bot_one_zero :
    treeInvCount (by decide : 0 < 1) (⊥ : SimpleGraph (Fin 1)) = 0 := by
  unfold treeInvCount
  have hc : ∀ {α : Type} {inst : Fintype α}, @Fintype.card α inst = Nat.card α :=
    fun {α} {inst} => (@Nat.card_eq_fintype_card α inst).symm
  rw [hc]
  have : IsEmpty {p : Fin 1 × Fin 1 // IsTreeInversion (by decide : 0 < 1) (⊥ : SimpleGraph (Fin 1)) p.1 p.2} :=
    ⟨fun ⟨⟨v, _⟩, h⟩ => h.1 (by omega)⟩
  exact Nat.card_of_isEmpty

/-- Hypothesis-satisfiability witness for `generic_diag_formula`: `∃ n, 1 ≤ n ∧ ∃ d : Fin n → ZMod 3, IsGenericDiag d`. -/
theorem nonvacuity_generic_diag :
    ∃ (n : ℕ) (_ : 1 ≤ n) (d : Fin n → ZMod 3) (_ : IsGenericDiag d), True :=
  ⟨3, by decide, ![1, 1, 1], isGenericDiag_zmod3_ones, trivial⟩

/-- Hypothesis-satisfiability witness for `prescribedDiagPoly_degree_and_monic` and `prescribedDiagPoly_spectral_gap`:
there exist `n ≥ 4`, a trace-zero diagonal over `ZMod 5` and a zero-sum partition for it. -/
theorem nonvacuity_trace_zero_n4 :
    ∃ (n : ℕ) (_ : 4 ≤ n) (d : Fin n → ZMod 5) (_ : (∑ i : Fin n, d i) = 0)
      (σ : Finpartition (Finset.univ : Finset (Fin n))) (_ : IsZeroSumPartition d σ), True := by
  refine ⟨4, le_rfl, ![1, 4, 2, 3], by simp [Fin.sum_univ_four]; decide,
    Finpartition.indiscrete Finset.univ_nonempty.ne_empty, fun C hC => ?_, trivial⟩
  rw [Finpartition.indiscrete_parts, Finset.mem_singleton] at hC
  subst hC
  simp [Fin.sum_univ_four]
  decide

/-- Hypothesis-satisfiability witness for `prescribed_diag_subset_invariance`: two distinct diagonals over `ZMod 7`
with identical zero-sum subsets (`![1, 1, 5]` and `![1, 2, 4]`, both generic). -/
theorem nonvacuity_subset_invariance :
    ∃ (d₁ d₂ : Fin 3 → ZMod 7) (_ : d₁ ≠ d₂)
      (_ : IsGenericDiag d₁) (_ : IsGenericDiag d₂)
      (_ : ∀ S : Finset (Fin 3), (∑ i ∈ S, d₁ i = 0) ↔ (∑ i ∈ S, d₂ i = 0)), True := by
  refine ⟨![1, 1, 5], ![1, 2, 4], by intro h; have := congrFun h 1; simp at this; revert this; decide,
    ?_, ?_, ?_, trivial⟩
  · constructor
    · simp [Fin.sum_univ_three]; decide
    · intro S hne hne_u
      revert S; decide
  · constructor
    · simp [Fin.sum_univ_three]; decide
    · intro S hne hne_u
      revert S; decide
  · intro S; revert S; decide

/-! ### 8. Negative definition tests (`≠`) for every value-valued definition -/

theorem nilpotentCount_zmod2_one_ne_zero : nilpotentCount (ZMod 2) 1 ≠ 0 := by
  rw [nilpotentCount_zmod2_one]; decide

theorem distinctPairs_example_ne_zero : distinctPairs (![(0 : ZMod 2), 0, 1]) ≠ 0 := by
  rw [distinctPairs_example]; decide

theorem prescribedDiagNilpotentCount_zmod2_one_nonzero_ne_one :
    prescribedDiagNilpotentCount (ZMod 2) (![(1 : ZMod 2)]) ≠ 1 := by
  rw [prescribedDiagNilpotentCount_zmod2_one_nonzero]; decide

theorem spanningSubgraphCount_zmod2_one_zero_ne_zero :
    spanningSubgraphCount (ZMod 2) (![(0 : ZMod 2)]) ≠ 0 := by
  rw [spanningSubgraphCount_zmod2_one_zero]; decide

theorem prescribedDiagPoly_nonzero_trace_ne_one :
    prescribedDiagPoly (![(1 : ZMod 2), 0]) ≠ 1 := by
  rw [prescribedDiagPoly_nonzero_trace_eq_zero]; exact zero_ne_one

theorem connGraphPoly_one_ne_zero : connGraphPoly 1 ≠ 0 := by
  rw [connGraphPoly_one_sanity]; exact one_ne_zero

theorem treeInversionPoly_one_ne_zero : treeInversionPoly 1 ≠ 0 := by
  rw [treeInversionPoly_one_sanity]; exact one_ne_zero

theorem treeInvCount_path021_ne_zero :
    treeInvCount (by decide : 0 < 3) path021 ≠ 0 :=
  Nat.ne_of_gt treeInvCount_path021_pos

theorem zeroDiagNilpotentCount_zmod2_one_ne_zero :
    zeroDiagNilpotentCount (ZMod 2) 1 ≠ 0 := by
  rw [zeroDiagNilpotentCount_zmod2_one]; decide

theorem zeroDiagPoly_one_ne_zero : zeroDiagPoly 1 ≠ 0 := by
  rw [zeroDiagPoly_one_sanity]; exact one_ne_zero

/-! ### 9. Canonical kernel hypothesis-satisfiability witnesses (`∃ ..., True`) for every hypothesis-bearing theorem -/

theorem fine_herstein_count_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : ℕ), True :=
  ⟨ZMod 2, inferInstance, inferInstance, 1, trivial⟩

theorem parabolic_fourier_nilpotent_nonvacuous :
    ∃ (K : Type) (inst : Field K) (inst_1 : Fintype K),
      let _ : Field K := inst
      let _ : Fintype K := inst_1
      ∃ (ψ : AddChar K ℂ) (_ : ψ ≠ 1) (n : ℕ) (_ : Fin n → K), True := by
  obtain ⟨ψ, hψ⟩ := exists_nontrivial_addChar_complex (ZMod 2)
  exact ⟨ZMod 2, inferInstance, inferInstance, ψ, hψ, 1, fun _ => 0, trivial⟩

theorem prescribed_diag_zero_of_trace_ne_zero_nonvacuous :
    ∃ (K : Type) (inst : Field K) (inst_1 : Fintype K),
      let _ : Field K := inst
      let _ : Fintype K := inst_1
      ∃ (n : ℕ) (d : Fin n → K) (_ : (∑ i : Fin n, d i) ≠ 0), True :=
  ⟨ZMod 2, inferInstance, inferInstance, 1, ![1], by simp, trivial⟩

theorem prescribed_diag_spanning_subgraph_formula_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (n : ℕ) (_ : 1 ≤ n) (_ : Fin n → K), True :=
  ⟨ZMod 2, inferInstance, inferInstance, 1, le_rfl, fun _ => 0, trivial⟩

theorem prescribed_diag_set_partition_formula_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (n : ℕ) (_ : 1 ≤ n) (_ : Fin n → K), True :=
  ⟨ZMod 2, inferInstance, inferInstance, 1, le_rfl, fun _ => 0, trivial⟩

theorem prescribed_diag_extension_poly_nonvacuous :
    ∃ (K : Type) (L : Type) (inst : Field K) (inst_1 : Field L) (inst_2 : Fintype L),
      let _ : Field K := inst
      let _ : Field L := inst_1
      let _ : Fintype L := inst_2
      ∃ (_ : K →+* L) (n : ℕ) (_ : 1 ≤ n) (_ : Fin n → K), True :=
  ⟨ZMod 2, ZMod 2, inferInstance, inferInstance, inferInstance,
    RingHom.id (ZMod 2), 1, le_rfl, fun _ => 0, trivial⟩

theorem connGraphPoly_recurrence_nonvacuous :
    ∃ (m : ℕ) (_ : 1 ≤ m), True :=
  ⟨1, le_rfl, trivial⟩

theorem connGraphPoly_eq_treeInversionPoly_nonvacuous :
    ∃ (m : ℕ) (_ : 1 ≤ m), True :=
  ⟨1, le_rfl, trivial⟩

theorem zeroDiag_potts_formula_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (n : ℕ) (_ : 1 ≤ n), True :=
  ⟨ZMod 2, inferInstance, inferInstance, 1, le_rfl, trivial⟩

theorem zeroDiagNilpotentCount_eq_eval_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (n : ℕ) (_ : 1 ≤ n), True :=
  ⟨ZMod 2, inferInstance, inferInstance, 1, le_rfl, trivial⟩

theorem prescribedDiagPoly_degree_and_monic_nonvacuous :
    ∃ (K : Type) (inst : Field K),
      let _ : Field K := inst
      ∃ (n : ℕ) (_ : 3 ≤ n) (d : Fin n → K) (_ : (∑ i : Fin n, d i) = 0), True :=
  ⟨ZMod 2, inferInstance, 3, le_rfl, fun _ => 0, by simp, trivial⟩

theorem zeroDiagPoly_degree_and_monic_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n), True :=
  ⟨3, le_rfl, trivial⟩

theorem prescribedDiagPoly_lowest_coeff_nonvacuous :
    ∃ (K : Type) (inst : Field K),
      let _ : Field K := inst
      ∃ (n : ℕ) (_ : 1 ≤ n) (d : Fin n → K) (_ : (∑ i : Fin n, d i) = 0), True :=
  ⟨ZMod 2, inferInstance, 1, le_rfl, fun _ => 0, by simp, trivial⟩

theorem prescribedDiagPoly_spectral_gap_nonvacuous :
    ∃ (K : Type) (inst : Field K),
      let _ : Field K := inst
      ∃ (n : ℕ) (_ : 4 ≤ n) (d : Fin n → K) (_ : (∑ i : Fin n, d i) = 0), True :=
  ⟨ZMod 2, inferInstance, 4, le_rfl, fun _ => 0, by simp, trivial⟩

theorem prescribedDiagPoly_eval_one_nonvacuous :
    ∃ (K : Type) (inst : Field K),
      let _ : Field K := inst
      ∃ (n : ℕ) (_ : 1 ≤ n) (d : Fin n → K) (_ : (∑ i : Fin n, d i) = 0), True :=
  ⟨ZMod 2, inferInstance, 1, le_rfl, fun _ => 0, by simp, trivial⟩

theorem generic_diag_formula_nonvacuous :
    ∃ (K : Type) (inst : Field K) (inst_1 : Fintype K),
      let _ : Field K := inst
      let _ : Fintype K := inst_1
      ∃ (n : ℕ) (_ : 1 ≤ n) (d : Fin n → K) (_ : IsGenericDiag d), True :=
  ⟨ZMod 3, inferInstance, inferInstance, 3, by decide, ![1, 1, 1], isGenericDiag_zmod3_ones, trivial⟩

theorem prescribed_diag_subset_invariance_nonvacuous :
    ∃ (K₁ : Type) (K₂ : Type) (inst : Field K₁) (inst_1 : Fintype K₁)
      (inst_2 : Field K₂) (inst_3 : Fintype K₂),
      let _ : Field K₁ := inst
      let _ : Fintype K₁ := inst_1
      let _ : Field K₂ := inst_2
      let _ : Fintype K₂ := inst_3
      ∃ (n : ℕ) (_ : 1 ≤ n) (d₁ : Fin n → K₁) (d₂ : Fin n → K₂)
        (_ : Fintype.card K₁ = Fintype.card K₂)
        (_ : ∀ S : Finset (Fin n), (∑ i ∈ S, d₁ i = 0) ↔ (∑ i ∈ S, d₂ i = 0)), True := by
  have hiff : ∀ S : Finset (Fin 3),
      (∑ i ∈ S, (![(1 : ZMod 7), 1, 5]) i = 0) ↔
        (∑ i ∈ S, (![(1 : ZMod 7), 2, 4]) i = 0) := fun S => by
    revert S; decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ⟨ZMod 7, ZMod 7, inferInstance, inferInstance, inferInstance, inferInstance,
    3, by decide, ![1, 1, 5], ![1, 2, 4], rfl, hiff, trivial⟩

theorem prescribed_diag_le_zeroDiag_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (n : ℕ) (_ : 2 ≤ n) (_ : Fin n → K), True :=
  ⟨ZMod 2, inferInstance, inferInstance, 2, le_rfl, fun _ => 0, trivial⟩

theorem prescribed_diag_sum_total_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : ℕ), True :=
  ⟨ZMod 2, inferInstance, inferInstance, 1, trivial⟩

theorem exists_regular_nilpotent_prescribed_diag_nonvacuous :
    ∃ (K : Type) (inst : Field K),
      let _ : Field K := inst
      ∃ (n : ℕ) (_ : 1 ≤ n) (d : Fin n → K) (_ : (∑ i : Fin n, d i) = 0), True :=
  ⟨ZMod 2, inferInstance, 1, le_rfl, fun _ => 0, by simp, trivial⟩

theorem nilpotent_2x2_iff_nonvacuous :
    ∃ (K : Type) (inst : Field K),
      let _ : Field K := inst
      ∃ (A : Matrix (Fin 2) (Fin 2) K) (_ : A 0 0 + A 1 1 = 0), True :=
  ⟨ZMod 2, inferInstance, 0, by simp, trivial⟩

/-! ### 10. `maxZeroSumParts`, `TorusConj`, `OffDiag` -/

open Classical in
/-- Affirmative: for `d = 0` the partition into singletons is zero-sum, so the maximum is `n`. -/
theorem maxZeroSumParts_zero (n : ℕ) :
    maxZeroSumParts (fun _ : Fin n => (0 : ZMod 3)) = n := by
  unfold maxZeroSumParts
  apply le_antisymm
  · refine Finset.sup_le fun σ _ => ?_
    simpa using σ.card_parts_le_card
  · have hmem : (⊥ : Finpartition (Finset.univ : Finset (Fin n))) ∈
        (Finset.univ.filter fun σ : Finpartition (Finset.univ : Finset (Fin n)) =>
          IsZeroSumPartition (fun _ : Fin n => (0 : ZMod 3)) σ) := by
      simp [IsZeroSumPartition]
    have h := Finset.le_sup (f := fun σ : Finpartition (Finset.univ : Finset (Fin n)) =>
      σ.parts.card) hmem
    simpa [Finpartition.card_bot] using h

open Classical in
/-- Negative: a diagonal of nonzero trace has no zero-sum partition, so the maximum is `0`. -/
theorem maxZeroSumParts_trace_ne_zero : maxZeroSumParts (![(1 : ZMod 3), 0]) = 0 := by
  unfold maxZeroSumParts
  rw [Finset.filter_eq_empty_iff.mpr]
  · rfl
  · intro σ _
    exact no_zeroSumPartition_of_trace_ne_zero _ (by simp [Fin.sum_univ_two]) σ

/-- Negative: a diagonal with nonzero sum does not have a zero-sum partition with one block. -/
theorem maxZeroSumParts_trace_ne_zero_ne_one : maxZeroSumParts (![(1 : ZMod 3), 0]) ≠ 1 := by
  rw [maxZeroSumParts_trace_ne_zero]
  exact zero_ne_one

/-- Affirmative: `diag(2, 1)` conjugates `E₀₁` to `2 E₀₁` over `ZMod 3`. -/
theorem torusConj_yes :
    TorusConj (!![(0 : ZMod 3), 1; 0, 0]) (!![(0 : ZMod 3), 2; 0, 0]) := by
  refine ⟨![Units.mk0 2 (by decide), 1], ?_⟩
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp

/-- Negative: `E₀₁` is not conjugate to `0`. -/
theorem torusConj_no :
    ¬ TorusConj (!![(0 : ZMod 3), 1; 0, 0]) (0 : Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
  rintro ⟨t, ht⟩
  have h := congrFun (congrFun ht 0) 1
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  have h1 : (t 0 : ZMod 3) * 1 * ((t 1 : ZMod 3))⁻¹ = 0 := h.symm
  exact mul_ne_zero (mul_ne_zero (t 0).ne_zero one_ne_zero) (inv_ne_zero (t 1).ne_zero) h1

/-- Affirmative: a `2 × 2` matrix has two off-diagonal positions. -/
theorem card_offDiag_two : Fintype.card (OffDiag 2) = 2 := by decide

/-- Negative: a `1 × 1` matrix has no off-diagonal position. -/
theorem isEmpty_offDiag_one : IsEmpty (OffDiag 1) := by
  refine ⟨fun p => p.2 (Subsingleton.elim _ _)⟩

/-- Negative: the same fact, stated as a negation. -/
theorem not_nonempty_offDiag_one : ¬ Nonempty (OffDiag 1) :=
  not_nonempty_iff.mpr isEmpty_offDiag_one

/-! ### 11. `genericMatrix`, `nilpotentIdeal`, `NilpotentCoordRing`, `universalMatrix` -/

/-- Affirmative: the diagonal of the generic matrix is `d`. -/
theorem genericMatrix_diag {F : Type*} [Field F] {n : ℕ} (d : Fin n → F) (i : Fin n) :
    genericMatrix d i i = MvPolynomial.C (d i) := by
  simp [genericMatrix]

/-- Negative: an off-diagonal entry of the generic matrix is a variable, not a constant. -/
theorem genericMatrix_offDiag_ne_C (c : ZMod 3) :
    genericMatrix (fun _ : Fin 2 => (0 : ZMod 3)) 0 1 ≠ MvPolynomial.C c := by
  intro h
  have h1 := congrArg (MvPolynomial.eval fun _ => c + 1) h
  simp [genericMatrix] at h1

/-- The zero matrix is a point of the scheme for `d = 0`: the ideal vanishes there. -/
theorem nilpotentIdeal_zero_point (n : ℕ) (f : MvPolynomial (OffDiag n) (ZMod 3)) (hn : 1 ≤ n)
    (hf : f ∈ nilpotentIdeal (fun _ : Fin n => (0 : ZMod 3))) :
    MvPolynomial.aeval (fun _ : OffDiag n => (0 : ZMod 3)) f = 0 :=
  (nilpotentIdeal_zeros (L := ZMod 3) (fun _ : Fin n => (0 : ZMod 3)) (by simp) 0
    (by ext i; simp)).mpr (zero_pow (by omega)) f hf

/-- Negative: `1` is not in the ideal for `d = 0`. -/
theorem one_notMem_nilpotentIdeal :
    (1 : MvPolynomial (OffDiag 3) (ZMod 3)) ∉ nilpotentIdeal (fun _ : Fin 3 => (0 : ZMod 3)) := by
  intro h
  have h0 := nilpotentIdeal_zero_point 3 1 (by decide) h
  simp at h0

/-- Affirmative: for `n = 2` and `d = 0`, the product of the two variables is in the ideal. -/
theorem mul_mem_nilpotentIdeal_two :
    (MvPolynomial.X ⟨(0, 1), by decide⟩ * MvPolynomial.X ⟨(1, 0), by decide⟩ :
      MvPolynomial (OffDiag 2) (ZMod 3)) ∈ nilpotentIdeal (fun _ : Fin 2 => (0 : ZMod 3)) := by
  have hmem : (genericMatrix (fun _ : Fin 2 => (0 : ZMod 3))).charpoly.coeff 0 ∈
      nilpotentIdeal (fun _ : Fin 2 => (0 : ZMod 3)) :=
    Ideal.subset_span ⟨⟨0, by decide⟩, rfl⟩
  have hdet := Matrix.det_eq_sign_charpoly_coeff (genericMatrix (fun _ : Fin 2 => (0 : ZMod 3)))
  have hval : (genericMatrix (fun _ : Fin 2 => (0 : ZMod 3))).charpoly.coeff 0 =
      -(MvPolynomial.X ⟨(0, 1), by decide⟩ * MvPolynomial.X ⟨(1, 0), by decide⟩) := by
    rw [Matrix.det_fin_two] at hdet
    simpa [genericMatrix] using hdet.symm
  rw [hval] at hmem
  simpa using hmem

/-- Negative: for `n = 2` and `d = 0`, a single variable is not in the ideal. -/
theorem X_notMem_nilpotentIdeal_two :
    (MvPolynomial.X ⟨(0, 1), by decide⟩ : MvPolynomial (OffDiag 2) (ZMod 3)) ∉
      nilpotentIdeal (fun _ : Fin 2 => (0 : ZMod 3)) := by
  intro h
  have h0 := (nilpotentIdeal_zeros (L := ZMod 3) (fun _ : Fin 2 => (0 : ZMod 3)) (by simp)
    (!![(0 : ZMod 3), 1; 0, 0]) (by ext i; fin_cases i <;> simp)).mpr
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two])
    _ h
  simp at h0

/-- Affirmative: the coordinate ring for `n = 3`, `d = 0` is nonzero. -/
theorem nilpotentCoordRing_nontrivial :
    Nontrivial (NilpotentCoordRing (fun _ : Fin 3 => (0 : ZMod 3))) :=
  Ideal.Quotient.nontrivial_iff.mpr
    ((Ideal.ne_top_iff_one _).mpr one_notMem_nilpotentIdeal)

/-- Over `ZMod 3` the coordinate ring for `n = 2` and `d = 0` has zero divisors.
This rules out extending the integrality theorem to all trace-zero diagonals of size two. -/
theorem nilpotentCoordRing_two_not_domain :
    ¬ IsDomain (NilpotentCoordRing (fun _ : Fin 2 => (0 : ZMod 3))) := by
  intro h
  have hp := (Ideal.Quotient.isDomain_iff_prime _).mp h
  rcases hp.mem_or_mem mul_mem_nilpotentIdeal_two with h1 | h1
  · exact X_notMem_nilpotentIdeal_two h1
  · have h0 := (nilpotentIdeal_zeros (L := ZMod 3) (fun _ : Fin 2 => (0 : ZMod 3)) (by simp)
      (!![(0 : ZMod 3), 0; 1, 0]) (by ext i; fin_cases i <;> simp)).mpr
      (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]) _ h1
    simp at h0

/-- Affirmative: the diagonal of the tautological matrix is `d`. -/
theorem universalMatrix_diag {F : Type*} [Field F] {n : ℕ} (d : Fin n → F) (i : Fin n) :
    universalMatrix d i i = algebraMap F (NilpotentCoordRing d) (d i) := by
  simp only [universalMatrix, Matrix.map_apply, genericMatrix_diag]
  rfl

/-- Negative: the tautological matrix for `n = 2`, `d = 0` is not zero. -/
theorem universalMatrix_two_ne_zero :
    universalMatrix (fun _ : Fin 2 => (0 : ZMod 3)) ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun h 0) 1
  refine X_notMem_nilpotentIdeal_two (Ideal.Quotient.eq_zero_iff_mem.mp ?_)
  simpa [universalMatrix, genericMatrix] using h1

/-! ### 12. Witnesses for the hypotheses of the remaining theorems of `Challenge.lean` -/

theorem prescribed_diag_literal_formula_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (n : ℕ) (_ : 1 ≤ n) (_ : Fin n → K), True :=
  ⟨ZMod 2, inferInstance, inferInstance, 1, le_rfl, fun _ => 0, trivial⟩

theorem no_zeroSumPartition_of_trace_ne_zero_witness :
    ∃ d : Fin 2 → ZMod 3, (∑ i : Fin 2, d i) ≠ 0 ∧
      ∀ σ : Finpartition (Finset.univ : Finset (Fin 2)), ¬ IsZeroSumPartition d σ := by
  have h : (∑ i : Fin 2, (![(1 : ZMod 3), 0]) i) ≠ 0 := by simp [Fin.sum_univ_two]
  exact ⟨_, h, no_zeroSumPartition_of_trace_ne_zero _ h⟩

/-- One witness with `n = 5` serves `prescribedDiagPoly_natDegree_leadingCoeff`,
`prescribedDiagPoly_next_coeff`, `prescribedDiagPoly_order_at_one`,
`prescribed_diag_ge_generic`, `nilpotentCoordRing_geometrically_integral`,
`nilpotentCoordRing_dimension` and `nilpotentCoordRing_smoothLocus`. Four of their conclusions
are read off for it. -/
theorem trace_zero_n5_nonvacuous :
    ∃ d : Fin 5 → ZMod 3, d ≠ 0 ∧ (∑ i : Fin 5, d i) = 0 ∧
      (prescribedDiagPoly d).coeff 12 = -5 ∧
      IsDomain (TensorProduct (ZMod 3) (ZMod 3) (NilpotentCoordRing d)) ∧
      ringKrullDim (NilpotentCoordRing d) = 16 ∧
      (Algebra.smoothLocus (ZMod 3) (NilpotentCoordRing d)).Nonempty := by
  obtain ⟨d, hd0, hd⟩ : ∃ d : Fin 5 → ZMod 3, d ≠ 0 ∧ (∑ i : Fin 5, d i) = 0 := by
    refine ⟨![1, 2, 0, 0, 0], ?_, by decide⟩
    intro h
    have := congrFun h 0
    revert this
    decide
  have h1 := prescribedDiagPoly_next_coeff (n := 5) le_rfl d hd
  have h2 := (nilpotentCoordRing_dimension (n := 5) (by decide) d hd).1
  norm_num at h1 h2
  exact ⟨d, hd0, hd, h1, nilpotentCoordRing_geometrically_integral (by decide) d hd (ZMod 3), h2,
    (nilpotentCoordRing_smoothLocus (by decide) d hd).2⟩

theorem generic_diag_formula_connGraph_nonvacuous :
    ∃ d : Fin 3 → ZMod 3, IsGenericDiag d :=
  ⟨![1, 1, 1], isGenericDiag_zmod3_ones⟩

theorem generic_diag_torus_orbit_count_nonvacuous :
    ∃ d : Fin 3 → ZMod 3, IsGenericDiag d :=
  ⟨![1, 1, 1], isGenericDiag_zmod3_ones⟩

theorem torusConj_preserves_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) (ZMod 3), A ≠ B ∧ TorusConj A B :=
  ⟨_, _, fun h => absurd (congrFun (congrFun h 0) 1) (by decide), torusConj_yes⟩

theorem generic_diag_torus_free_witness :
    ∃ (d : Fin 3 → ZMod 3) (A : Matrix (Fin 3) (Fin 3) (ZMod 3)),
      IsGenericDiag d ∧ A ^ 3 = 0 ∧ Matrix.diag A = d := by
  obtain ⟨A, hA, -, hd⟩ := exists_regular_nilpotent_prescribed_diag (K := ZMod 3) (n := 3)
    (by decide) ![1, 1, 1] isGenericDiag_zmod3_ones.1
  exact ⟨_, A, isGenericDiag_zmod3_ones, hA, hd⟩

theorem prescribed_diag_partition_invariance_witness :
    ∃ d₁ d₂ : Fin 3 → ZMod 3, d₁ ≠ d₂ ∧
      ∀ σ : Finpartition (Finset.univ : Finset (Fin 3)),
        IsZeroSumPartition d₁ σ ↔ IsZeroSumPartition d₂ σ := by
  refine ⟨![1, 1, 1], ![2, 2, 2], by decide, fun σ => ?_⟩
  have h : ∀ S : Finset (Fin 3), (∑ i ∈ S, (![(1 : ZMod 3), 1, 1]) i = 0) ↔
      (∑ i ∈ S, (![(2 : ZMod 3), 2, 2]) i = 0) := by decide
  exact forall₂_congr fun C _ => h C

theorem prescribed_diag_smul_invariance_witness :
    ∃ c : ZMod 3, c ≠ 0 ∧ c ≠ 1 ∧ ∀ d : Fin 3 → ZMod 3,
      prescribedDiagNilpotentCount (ZMod 3) (c • d) = prescribedDiagNilpotentCount (ZMod 3) d :=
  ⟨2, by decide, by decide, fun d => prescribed_diag_smul_invariance (ZMod 3) d (by decide)⟩

theorem prescribed_diag_strict_mono_witness :
    ∃ d d' : Fin 3 → ZMod 3,
      (∀ σ : Finpartition (Finset.univ : Finset (Fin 3)),
        IsZeroSumPartition d σ → IsZeroSumPartition d' σ) ∧
      ∃ σ : Finpartition (Finset.univ : Finset (Fin 3)),
        IsZeroSumPartition d' σ ∧ ¬ IsZeroSumPartition d σ :=
  ⟨![1, 2, 0], fun _ => 0, fun _ _ C _ => by simp, ⊥, fun C _ => by simp,
    isZeroSumPartition_discrete_no⟩

theorem nilpotentIdeal_zeros_witness :
    ∃ (d : Fin 3 → ZMod 3) (A : Matrix (Fin 3) (Fin 3) (ZMod 3)),
      (∑ i, d i) = 0 ∧ Matrix.diag A = (fun i => algebraMap (ZMod 3) (ZMod 3) (d i)) ∧
        A ^ 3 = 0 ∧
        ∀ f ∈ nilpotentIdeal d, MvPolynomial.aeval (fun p : OffDiag 3 => A p.1.1 p.1.2) f = 0 := by
  obtain ⟨A, hA, -, hd⟩ := exists_regular_nilpotent_prescribed_diag (K := ZMod 3) (n := 3)
    (by decide) ![1, 1, 1] isGenericDiag_zmod3_ones.1
  have hd' : Matrix.diag A = fun i => algebraMap (ZMod 3) (ZMod 3) ((![1, 1, 1]) i) := by
    rw [hd]; rfl
  exact ⟨![1, 1, 1], A, isGenericDiag_zmod3_ones.1, hd', hA,
    (nilpotentIdeal_zeros _ isGenericDiag_zmod3_ones.1 A hd').mpr hA⟩

theorem two_by_two_nonzero_diag_witness :
    ∃ a : ZMod 3, a ≠ 0 ∧ ringKrullDim (NilpotentCoordRing ![a, -a]) = 1 :=
  ⟨1, by decide, (two_by_two_nonzero_diag.{0, 0} (ZMod 3) 1 (by decide)).2.2.2.1⟩

/-! ### 13. Hypothesis witnesses in the binder form of each theorem

Each statement below asks for values of all the binders of one theorem at once, hypotheses
included. The examples use `ZMod 3`. Some reuse the data from the `_witness` theorems above. -/

theorem generic_diag_torus_free_nonvacuous :
    ∃ (K : Type) (inst : Field K) (n : ℕ) (d : Fin n → K) (_ : IsGenericDiag d)
      (A : Matrix (Fin n) (Fin n) K) (_ : A ^ n = 0) (_ : Matrix.diag A = d)
      (_ : Fin n → Kˣ), True := by
  obtain ⟨d, A, hd, hA, hdA⟩ := generic_diag_torus_free_witness
  exact ⟨ZMod 3, inferInstance, 3, d, hd, A, hA, hdA, fun _ => 1, trivial⟩

theorem nilpotentCoordRing_geometrically_integral_nonvacuous :
    ∃ (F : Type) (inst : Field F) (n : ℕ) (_ : 3 ≤ n) (d : Fin n → F)
      (_ : (∑ i : Fin n, d i) = 0) (L : Type) (inst_1 : Field L) (_ : Algebra F L), True :=
  ⟨ZMod 3, inferInstance, 3, le_rfl, ![1, 1, 1], isGenericDiag_zmod3_ones.1,
    ZMod 3, inferInstance, inferInstance, trivial⟩

theorem nilpotentIdeal_zeros_nonvacuous :
    ∃ (F : Type) (L : Type) (inst : Field F) (inst_1 : Field L) (inst_2 : Algebra F L)
      (n : ℕ) (d : Fin n → F) (_ : (∑ i : Fin n, d i) = 0) (A : Matrix (Fin n) (Fin n) L)
      (_ : Matrix.diag A = fun i => algebraMap F L (d i)), True := by
  obtain ⟨d, A, hd, hA, -⟩ := nilpotentIdeal_zeros_witness
  exact ⟨ZMod 3, ZMod 3, inferInstance, inferInstance, inferInstance, 3, d, hd, A, hA, trivial⟩

theorem no_zeroSumPartition_of_trace_ne_zero_nonvacuous :
    ∃ (K : Type) (inst : Field K) (n : ℕ) (d : Fin n → K) (_ : (∑ i : Fin n, d i) ≠ 0)
      (_ : Finpartition (Finset.univ : Finset (Fin n))), True :=
  ⟨ZMod 3, inferInstance, 1, fun _ => 1, by simp, ⊥, trivial⟩

theorem prescribedDiagPoly_next_coeff_nonvacuous :
    ∃ (K : Type) (inst : Field K) (n : ℕ) (_ : 5 ≤ n) (d : Fin n → K)
      (_ : (∑ i : Fin n, d i) = 0), True :=
  ⟨ZMod 3, inferInstance, 5, le_rfl, ![1, 2, 0, 0, 0], by decide, trivial⟩

theorem prescribed_diag_ge_generic_nonvacuous :
    ∃ (K : Type) (inst : Field K) (_ : Fintype K) (n : ℕ) (_ : 1 ≤ n) (d : Fin n → K)
      (_ : (∑ i : Fin n, d i) = 0), True :=
  ⟨ZMod 3, inferInstance, inferInstance, 3, by decide, ![1, 2, 0], by decide, trivial⟩

theorem prescribed_diag_partition_invariance_nonvacuous :
    ∃ (K₁ : Type) (K₂ : Type) (inst : Field K₁) (inst_1 : Fintype K₁) (inst_2 : Field K₂)
      (inst_3 : Fintype K₂) (n : ℕ) (_ : 1 ≤ n) (d₁ : Fin n → K₁) (d₂ : Fin n → K₂)
      (_ : Fintype.card K₁ = Fintype.card K₂)
      (_ : ∀ σ : Finpartition (Finset.univ : Finset (Fin n)),
        IsZeroSumPartition d₁ σ ↔ IsZeroSumPartition d₂ σ), True := by
  obtain ⟨d₁, d₂, -, h⟩ := prescribed_diag_partition_invariance_witness
  exact ⟨ZMod 3, ZMod 3, inferInstance, inferInstance, inferInstance, inferInstance, 3,
    by decide, d₁, d₂, rfl, h, trivial⟩

theorem prescribed_diag_perm_invariance_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (n : ℕ) (_ : Fin n → K)
      (_ : Equiv.Perm (Fin n)), True :=
  ⟨ZMod 3, inferInstance, inferInstance, 3, ![1, 2, 0], Equiv.swap 0 1, trivial⟩

theorem prescribed_diag_smul_invariance_nonvacuous :
    ∃ (K : Type) (inst : Field K) (_ : Fintype K) (n : ℕ) (_ : Fin n → K) (c : K)
      (_ : c ≠ 0), True :=
  ⟨ZMod 3, inferInstance, inferInstance, 3, ![1, 2, 0], 2, by decide, trivial⟩

theorem prescribed_diag_strict_mono_nonvacuous :
    ∃ (K : Type) (inst : Field K) (_ : Fintype K) (n : ℕ) (_ : 1 ≤ n) (d : Fin n → K)
      (d' : Fin n → K)
      (_ : ∀ σ : Finpartition (Finset.univ : Finset (Fin n)),
        IsZeroSumPartition d σ → IsZeroSumPartition d' σ)
      (_ : ∃ σ : Finpartition (Finset.univ : Finset (Fin n)),
        IsZeroSumPartition d' σ ∧ ¬ IsZeroSumPartition d σ), True := by
  obtain ⟨d, d', h, h'⟩ := prescribed_diag_strict_mono_witness
  exact ⟨ZMod 3, inferInstance, inferInstance, 3, by decide, d, d', h, h', trivial⟩

theorem torusConj_preserves_nonvacuous :
    ∃ (K : Type) (inst : Field K) (n : ℕ) (A : Matrix (Fin n) (Fin n) K)
      (B : Matrix (Fin n) (Fin n) K) (_ : TorusConj A B), True := by
  obtain ⟨A, B, -, h⟩ := torusConj_preserves_witness
  exact ⟨ZMod 3, inferInstance, 2, A, B, h, trivial⟩

theorem two_by_two_nonzero_diag_nonvacuous :
    ∃ (F : Type) (inst : Field F) (a : F) (_ : a ≠ 0), True :=
  ⟨ZMod 3, inferInstance, 1, by decide, trivial⟩

theorem two_by_two_zero_diag_two_lines_nonvacuous :
    ∃ (F : Type) (_ : Field F), True :=
  ⟨ZMod 3, inferInstance, trivial⟩

end NilpotentMatricesPrescribedDiagonalCount.Sanity
