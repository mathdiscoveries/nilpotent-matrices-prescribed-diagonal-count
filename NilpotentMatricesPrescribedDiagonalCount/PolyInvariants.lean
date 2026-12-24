/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NilpotentMatricesPrescribedDiagonalCount.Defs
public import NilpotentMatricesPrescribedDiagonalCount.GraphTreeInversion
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Polynomial Invariants of `c_m(X)`, `P_d(X)`, and `Z_n(X)` (A1)

Pure-kernel Lean 4 proofs (`0 sorry`, `0 native_decide`, standard 3 axioms):
- `connGraphPoly_monic_and_natDegree`: `c_m(X)` is monic of degree `C(m, 2)` (`m ≥ 1`)
- `connGraphPoly_eval_zero`: `c_m(0) = (-1)^(m-1) * (m-1)!` (`m ≥ 1`)
- `connGraphPoly_eval_one`: `c_m(1) = if m = 1 then 1 else 0` (`m ≥ 1`)
- `connGraphPoly_top_gap`: for `m ≥ 3`, `c_m(X) = X^(C(m,2)) - m * X^(C(m,2)-(m-1)) + O(...)`
- `zeroDiagAux_recurrence` and explicit `zeroDiagPoly 1, 2, 3, 4`
- `prescribedDiagPoly_degree_and_monic` for trace-zero `d` and `zeroDiagPoly_degree_and_monic`,
  both for `n ≥ 3`
- `prescribedDiagPoly_lowest_coeff`, `prescribedDiagPoly_spectral_gap`, `prescribedDiagPoly_eval_one`
- `prescribedDiagPoly_next_coeff` (`n ≥ 5`, `∑ d_i = 0`): the coefficient of `X^((n-1)² - (n-1))` is
  `-n`
-/

@[expose] public section

set_option autoImplicit false

namespace NilpotentMatricesPrescribedDiagonalCount

open Polynomial

/-! ### Part 1: Degree, Monicity, Special Evaluations, and Spectral Gap of `c_m(X)` -/

/-- `connGraphPoly m` is monic of `natDegree = Nat.choose m 2` for every `m ≥ 1`. -/
theorem connGraphPoly_monic_and_natDegree {m : ℕ} (hm : 1 ≤ m) :
    (connGraphPoly m).natDegree = Nat.choose m 2 ∧ (connGraphPoly m).Monic := by
  classical
  unfold connGraphPoly
  haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have htop_conn : (⊤ : SimpleGraph (Fin m)).Connected :=
    SimpleGraph.Connected.mk fun u v => by
      by_cases h : u = v
      · subst h; exact SimpleGraph.Reachable.refl u
      · exact SimpleGraph.Adj.reachable (show (⊤ : SimpleGraph (Fin m)).Adj u v from h)
  have htop_mem : (⊤ : SimpleGraph (Fin m)) ∈
      (Finset.univ.filter fun G : SimpleGraph (Fin m) => G.Connected) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, htop_conn⟩
  have htop_card : ∀ {inst : Fintype (⊤ : SimpleGraph (Fin m)).edgeSet},
      (@SimpleGraph.edgeFinset _ (⊤ : SimpleGraph (Fin m)) inst).card = Nat.choose m 2 := by
    intro inst
    have h1 : (@SimpleGraph.edgeFinset _ (⊤ : SimpleGraph (Fin m)) inst).card =
        (Finset.powersetCard 2 (Finset.univ : Finset (Fin m))).card := by
      refine Finset.card_bij (fun e _ => e.toFinset) ?_ ?_ ?_
      · intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          simpa [Sym2.toFinset_mk_eq] using Finset.card_pair he
      · intro e1 he1 e2 he2 h
        induction e1 using Sym2.ind with
        | _ a b =>
          induction e2 using Sym2.ind with
          | _ c d =>
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he1 he2
            simp only [Sym2.toFinset_mk_eq] at h
            have ha : a ∈ ({c, d} : Finset (Fin m)) := by rw [← h]; simp
            have hb : b ∈ ({c, d} : Finset (Fin m)) := by rw [← h]; simp
            rw [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact absurd rfl he1
            · rfl
            · exact Sym2.eq_swap
            · exact absurd rfl he1
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
        refine ⟨s(a, b), ?_, by simp [Sym2.toFinset_mk_eq]⟩
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact hab
    rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.add_sum_erase _ _ htop_mem, htop_card]
  have hlead_monic : ((X - 1 : Polynomial ℤ) ^ Nat.choose m 2).Monic :=
    (monic_X_sub_C (1 : ℤ)).pow _
  have hlead_deg : ((X - 1 : Polynomial ℤ) ^ Nat.choose m 2).natDegree = Nat.choose m 2 := by
    rw [natDegree_pow, show (X - 1 : Polynomial ℤ) = X - C 1 by simp, natDegree_X_sub_C, mul_one]
  have hrest_deg : (∑ G ∈ (Finset.univ.filter fun G : SimpleGraph (Fin m) => G.Connected).erase ⊤,
      (X - 1 : Polynomial ℤ) ^ G.edgeFinset.card).degree <
      ((X - 1 : Polynomial ℤ) ^ Nat.choose m 2).degree := by
    rw [Polynomial.degree_eq_natDegree hlead_monic.ne_zero, hlead_deg]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro G hG
    have hne : G ≠ ⊤ := (Finset.mem_erase.mp hG).1
    have hlt_card : G.edgeFinset.card < Nat.choose m 2 := by
      rw [← htop_card]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun e he => ?_, fun heq => hne ?_⟩
      · induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he ⊢
          exact G.ne_of_adj he
      · ext u v
        have h1 : s(u, v) ∈ G.edgeFinset ↔ s(u, v) ∈ (⊤ : SimpleGraph (Fin m)).edgeFinset := by
          rw [heq]
        simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using h1
    have hGmon : ((X - 1 : Polynomial ℤ) ^ G.edgeFinset.card).Monic :=
      (monic_X_sub_C (1 : ℤ)).pow _
    rw [Polynomial.degree_eq_natDegree hGmon.ne_zero, natDegree_pow,
      show (X - 1 : Polynomial ℤ) = X - C 1 by simp, natDegree_X_sub_C, mul_one]
    exact WithBot.coe_lt_coe.mpr hlt_card
  have hmon : (((X - 1 : Polynomial ℤ) ^ Nat.choose m 2) +
      ∑ G ∈ (Finset.univ.filter fun G : SimpleGraph (Fin m) => G.Connected).erase ⊤,
        (X - 1 : Polynomial ℤ) ^ G.edgeFinset.card).Monic :=
    hlead_monic.add_of_left hrest_deg
  have hdeg : (((X - 1 : Polynomial ℤ) ^ Nat.choose m 2) +
      ∑ G ∈ (Finset.univ.filter fun G : SimpleGraph (Fin m) => G.Connected).erase ⊤,
        (X - 1 : Polynomial ℤ) ^ G.edgeFinset.card).natDegree = Nat.choose m 2 := by
    rw [Polynomial.natDegree_eq_of_degree_eq_some]
    rw [Polynomial.degree_add_eq_left_of_degree_lt hrest_deg,
      Polynomial.degree_eq_natDegree hlead_monic.ne_zero, hlead_deg]
  exact ⟨hdeg, hmon⟩

/-- `connGraphPoly m` evaluated at `0` equals `(-1)^(m - 1) * (m - 1)!` for all `m ≥ 1`. -/
theorem connGraphPoly_eval_zero {m : ℕ} (hm : 1 ≤ m) :
    (connGraphPoly m).eval 0 = (-1 : ℤ) ^ (m - 1) * (Nat.factorial (m - 1) : ℤ) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [connGraphPoly_one]
    | succ m =>
      -- Evaluate connGraphPoly_recurrence at X = 0 for m + 2
      have hrec := congrArg (Polynomial.eval 0) (connGraphPoly_recurrence (m := m + 2) (by omega))
      have hch_pos : 0 < Nat.choose (m + 2) 2 := by
        rw [Nat.choose_two_right, show m + 2 - 1 = m + 1 by omega]
        have : 2 ≤ (m + 2) * (m + 1) := by nlinarith
        omega
      rw [Polynomial.eval_pow, Polynomial.eval_X, zero_pow hch_pos.ne',
        Polynomial.eval_finsetSum] at hrec
      have hsplit : Finset.Icc 1 (m + 2) =
          insert (m + 2) (insert (m + 1) (Finset.Icc 1 m)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hrec
      have htail0 : ∑ k ∈ Finset.Icc 1 m,
          Polynomial.eval 0 ((Nat.choose (m + 2 - 1) (k - 1) : Polynomial ℤ) *
            connGraphPoly k * X ^ Nat.choose (m + 2 - k) 2) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hpos : 0 < Nat.choose (m + 2 - k) 2 := by
          rw [Nat.choose_two_right]
          have : 2 ≤ (m + 2 - k) * (m + 2 - k - 1) := by
            have h1 : 2 ≤ m + 2 - k := by omega
            have h2 : 1 ≤ m + 2 - k - 1 := by omega
            nlinarith
          omega
        simp [Polynomial.eval_mul, Polynomial.eval_pow, zero_pow hpos.ne']
      rw [htail0, add_zero] at hrec
      have hch1 : Nat.choose (m + 1) (m + 1) = 1 := Nat.choose_self (m + 1)
      have hch2 : Nat.choose (m + 1) m = m + 1 := by
        have hsym := Nat.choose_symm (n := m + 1) (k := 1) (by omega)
        simp only [Nat.add_sub_cancel, Nat.choose_one_right] at hsym
        exact hsym
      have hch0 : Nat.choose 0 2 = 0 := by decide
      have hm21 : m + 2 - 1 = m + 1 := by omega
      simp only [hm21, Nat.add_sub_cancel, Nat.sub_self, hch0, pow_zero, mul_one,
        Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_one, hch1, Nat.cast_one,
        one_mul, show m + 2 - (m + 1) = 1 by omega, Nat.choose_eq_zero_of_lt (by omega : 1 < 2),
        hch2] at hrec
      have hprev := ih (by omega)
      simp only [Nat.add_sub_cancel] at hprev ⊢
      have hfac : (Nat.factorial (m + 1) : ℤ) = (m + 1 : ℤ) * (Nat.factorial m : ℤ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfac, pow_succ]
      rw [hprev] at hrec
      push_cast at hrec
      linear_combination -hrec

/-- `connGraphPoly m` evaluated at `1` equals `1` if `m = 1` and `0` if `m ≥ 2`. -/
theorem connGraphPoly_eval_one {m : ℕ} (hm : 1 ≤ m) :
    (connGraphPoly m).eval 1 = if m = 1 then 1 else 0 := by
  by_cases h1 : m = 1
  · subst h1; simp [connGraphPoly_one]
  · rw [if_neg h1, connGraphPoly_eq_treeInversionPoly hm]
    have hpos : m - 1 ≠ 0 := by omega
    simp [Polynomial.eval_mul, Polynomial.eval_pow, zero_pow hpos]

/-- Top-degree spectral gap of `connGraphPoly m` for all `m ≥ 3`:
coefficients for `1 ≤ j ≤ m - 2` below `C(m, 2)` vanish, and the coefficient at `C(m, 2) - (m - 1)` is `-m`. -/
theorem connGraphPoly_top_gap {m : ℕ} (hm : 3 ≤ m) :
    (∀ j : ℕ, 1 ≤ j → j ≤ m - 2 → (connGraphPoly m).coeff (Nat.choose m 2 - j) = 0) ∧
    (connGraphPoly m).coeff (Nat.choose m 2 - (m - 1)) = -(m : ℤ) := by
  -- From connGraphPoly_recurrence:
  -- X^(C(m,2)) - connGraphPoly m = ∑ k ∈ Icc 1 (m - 1), C(m-1, k-1) * connGraphPoly k * X^(C(m-k, 2))
  have hrec := connGraphPoly_recurrence (m := m) (by omega)
  have hsplit : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega)] at hrec
  have hch0 : Nat.choose 0 2 = 0 := by decide
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, hch0,
    pow_zero, mul_one] at hrec
  have hdiff : (X : Polynomial ℤ) ^ Nat.choose m 2 - connGraphPoly m =
      ∑ k ∈ Finset.Icc 1 (m - 1),
        (Nat.choose (m - 1) (k - 1) : Polynomial ℤ) *
          connGraphPoly k * X ^ Nat.choose (m - k) 2 := by
    linear_combination hrec
  -- Degree of k-th summand: C(k, 2) + C(m - k, 2) = C(m, 2) - k * (m - k)
  have hdeg_k : ∀ k ∈ Finset.Icc 1 (m - 1),
      ((Nat.choose (m - 1) (k - 1) : Polynomial ℤ) *
        connGraphPoly k * X ^ Nat.choose (m - k) 2).natDegree =
        Nat.choose m 2 - k * (m - k) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkm : k ≤ m - 1 := (Finset.mem_Icc.mp hk).2
    have hch_ne : (Nat.choose (m - 1) (k - 1) : ℤ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hmon := (connGraphPoly_monic_and_natDegree hk1).2
    have hdeg := (connGraphPoly_monic_and_natDegree hk1).1
    have hne1 : ((Nat.choose (m - 1) (k - 1) : Polynomial ℤ) * connGraphPoly k) ≠ 0 := by
      apply mul_ne_zero
      · exact_mod_cast hch_ne
      · exact hmon.ne_zero
    rw [natDegree_mul hne1 (pow_ne_zero _ X_ne_zero), natDegree_X_pow]
    rw [show (Nat.choose (m - 1) (k - 1) : Polynomial ℤ) = C (Nat.choose (m - 1) (k - 1) : ℤ) by simp,
      natDegree_C_mul hch_ne, hdeg]
    -- Show C(k, 2) + C(m - k, 2) + k * (m - k) = C(m, 2)
    have hid : 2 * (Nat.choose k 2 + Nat.choose (m - k) 2 + k * (m - k)) = 2 * Nat.choose m 2 := by
      have h2a : 2 * Nat.choose k 2 = k * (k - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
      have h2b : 2 * Nat.choose (m - k) 2 = (m - k) * (m - k - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (m - k)).two_dvd
      have h2m : 2 * Nat.choose m 2 = m * (m - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
      have h1 : k + (m - k) = m := Nat.add_sub_of_le (by omega)
      zify [h1, (by omega : 1 ≤ k), (by omega : 1 ≤ m - k), (by omega : 1 ≤ m)] at h2a h2b h2m ⊢
      nlinarith
    omega
  -- Helper: k * (m - k) ≥ m - 1 for 1 ≤ k ≤ m - 1, and strictly > m - 1 for 2 ≤ k ≤ m - 2
  have hprod_ge : ∀ k ∈ Finset.Icc 1 (m - 1), m - 1 ≤ k * (m - k) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkm : k ≤ m - 1 := (Finset.mem_Icc.mp hk).2
    zify [(by omega : 1 ≤ m), (by omega : k ≤ m)] at hk1 hkm ⊢
    nlinarith
  have hprod_gt : ∀ k ∈ Finset.Icc 1 (m - 1), k ≠ 1 → k ≠ m - 1 → m - 1 < k * (m - k) := by
    intro k hk hne1 hnem
    have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hkm2 : k ≤ m - 2 := by have := (Finset.mem_Icc.mp hk).2; omega
    zify [(by omega : 1 ≤ m), (by omega : 2 ≤ m), (by omega : k ≤ m)] at hk2 hkm2 ⊢
    nlinarith
  have hcm_gt : m - 1 < Nat.choose m 2 := by
    have h2 : 2 * Nat.choose m 2 = m * (m - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    zify [(by omega : 1 ≤ m)] at h2 ⊢
    nlinarith
  have hcm_ge : m - 1 ≤ Nat.choose m 2 := le_of_lt hcm_gt
  constructor
  · intro j hj1 hjm2
    have hcoeff := congrArg (fun p : Polynomial ℤ => p.coeff (Nat.choose m 2 - j)) hdiff
    rw [coeff_sub, coeff_X_pow, if_neg (by omega), zero_sub, finset_sum_coeff] at hcoeff
    have hsum0 : ∑ k ∈ Finset.Icc 1 (m - 1),
        ((Nat.choose (m - 1) (k - 1) : Polynomial ℤ) *
          connGraphPoly k * X ^ Nat.choose (m - k) 2).coeff (Nat.choose m 2 - j) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      apply coeff_eq_zero_of_natDegree_lt
      rw [hdeg_k k hk]
      have hge := hprod_ge k hk
      omega
    rw [hsum0] at hcoeff
    linarith
  · have hcoeff := congrArg (fun p : Polynomial ℤ => p.coeff (Nat.choose m 2 - (m - 1))) hdiff
    rw [coeff_sub, coeff_X_pow, if_neg (by omega), zero_sub, finset_sum_coeff] at hcoeff
    -- Split off k = 1 and k = m - 1 (which are distinct since m ≥ 3!)
    have h1_mem : 1 ∈ Finset.Icc 1 (m - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hm1_mem : m - 1 ∈ (Finset.Icc 1 (m - 1)).erase 1 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
    rw [← Finset.add_sum_erase _ _ h1_mem, ← Finset.add_sum_erase _ _ hm1_mem] at hcoeff
    have hrest0 : ∑ k ∈ ((Finset.Icc 1 (m - 1)).erase 1).erase (m - 1),
        ((Nat.choose (m - 1) (k - 1) : Polynomial ℤ) *
          connGraphPoly k * X ^ Nat.choose (m - k) 2).coeff (Nat.choose m 2 - (m - 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hnem : k ≠ m - 1 := (Finset.mem_erase.mp hk).1
      have hk' := (Finset.mem_erase.mp hk).2
      have hne1 : k ≠ 1 := (Finset.mem_erase.mp hk').1
      have hkI := (Finset.mem_erase.mp hk').2
      apply coeff_eq_zero_of_natDegree_lt
      rw [hdeg_k k hkI]
      have hgt := hprod_gt k hkI hne1 hnem
      omega
    rw [hrest0, add_zero] at hcoeff
    -- Evaluate k = 1 term: coeff = C(m-1, 0) * 1 = 1
    have ht1 : ((Nat.choose (m - 1) (1 - 1) : Polynomial ℤ) *
        connGraphPoly 1 * X ^ Nat.choose (m - 1) 2).coeff (Nat.choose m 2 - (m - 1)) = 1 := by
      have hexp : Nat.choose (m - 1) 2 = Nat.choose m 2 - (m - 1) := by
        have hrec_ch : Nat.choose m 2 = Nat.choose (m - 1) 2 + (m - 1) := by
          cases m with
          | zero => omega
          | succ r => simp [Nat.choose_succ_succ]; ring
        omega
      simp [connGraphPoly_one, hexp]
    -- Evaluate k = m - 1 term: coeff = C(m-1, m-2) * leadingCoeff(c_{m-1}) = m - 1
    have htm1 : ((Nat.choose (m - 1) (m - 1 - 1) : Polynomial ℤ) *
        connGraphPoly (m - 1) * X ^ Nat.choose (m - (m - 1)) 2).coeff (Nat.choose m 2 - (m - 1)) =
        (m - 1 : ℤ) := by
      have hexp1 : m - (m - 1) = 1 := by omega
      have hch : Nat.choose (m - 1) (m - 1 - 1) = m - 1 := by
        cases m with
        | zero => omega
        | succ r =>
          cases r with
          | zero => omega
          | succ r =>
            simp only [Nat.add_sub_cancel]
            have hsym := Nat.choose_symm (n := r + 1) (k := 1) (by omega)
            simp only [Nat.add_sub_cancel, Nat.choose_one_right] at hsym
            exact hsym
      have hdeg_m1 : (connGraphPoly (m - 1)).natDegree = Nat.choose m 2 - (m - 1) := by
        rw [(connGraphPoly_monic_and_natDegree (by omega)).1]
        have hrec_ch : Nat.choose m 2 = Nat.choose (m - 1) 2 + (m - 1) := by
          cases m with
          | zero => omega
          | succ r => simp [Nat.choose_succ_succ]; ring
        omega
      have hlc : (connGraphPoly (m - 1)).coeff (Nat.choose m 2 - (m - 1)) = 1 := by
        rw [← hdeg_m1]
        exact (connGraphPoly_monic_and_natDegree (by omega)).2.leadingCoeff
      rw [hexp1, Nat.choose_eq_zero_of_lt (by omega : 1 < 2), pow_zero, mul_one, hch]
      rw [show ((m - 1 : ℕ) : Polynomial ℤ) = C ((m - 1 : ℕ) : ℤ) by simp, coeff_C_mul, hlc, mul_one]
      have hm1_cast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
      exact hm1_cast
    rw [ht1, htm1] at hcoeff
    linarith

/-! ### Part 2: Partition Degree-Drop Bounds and Invariants of `P_d(X)` -/

/-- Elementary sum-of-squares bound: for `b : α → ℕ`, `∑ x ∈ s, (b x)^2 ≤ (∑ x ∈ s, b x)^2`. -/
lemma sum_sq_le_sq_sum {α : Type*} (s : Finset α) (b : α → ℕ) :
    ∑ x ∈ s, b x * b x ≤ (∑ x ∈ s, b x) * (∑ x ∈ s, b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 : (b a + ∑ x ∈ s, b x) * (b a + ∑ x ∈ s, b x) =
        b a * b a + 2 * b a * (∑ x ∈ s, b x) + (∑ x ∈ s, b x) * (∑ x ∈ s, b x) := by ring
    omega

/-- For any set partition `σ` of `Fin n`, `∑ C ∈ σ.parts, C.card = n`. -/
lemma sum_card_finpartition {n : ℕ} (σ : Finpartition (Finset.univ : Finset (Fin n))) :
    ∑ C ∈ σ.parts, C.card = n := by
  have h := Finset.card_biUnion (s := σ.parts) (t := id)
    (fun a ha b hb hab => σ.disjoint ha hb hab)
  have hbi : σ.parts.biUnion id = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    have hx : x ∈ Finset.univ := Finset.mem_univ x
    rw [← σ.sup_parts, Finset.mem_sup] at hx
    exact hx
  rw [hbi, Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

/-- For `n ≥ 1`, any `σ : Finpartition (Finset.univ : Finset (Fin n))` has `1 ≤ σ.parts.card`. -/
lemma card_parts_pos {n : ℕ} (hn : 1 ≤ n) (σ : Finpartition (Finset.univ : Finset (Fin n))) :
    1 ≤ σ.parts.card := by
  have hne : (Finset.univ : Finset (Fin n)) ≠ ⊥ := by
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact Finset.univ_nonempty.ne_empty
  exact Finset.card_pos.mpr (σ.parts_nonempty hne)

/-- Degree and monicity of each partition summand `T_σ(X)` in `P_d(X)`. -/
lemma partition_term_monic_and_natDegree {n : ℕ}
    (σ : Finpartition (Finset.univ : Finset (Fin n))) :
    let T : Polynomial ℤ :=
      X ^ Nat.choose (n - 1) 2 * (X ^ (σ.parts.card - 1) * ∏ C ∈ σ.parts, connGraphPoly C.card)
    T.natDegree = Nat.choose (n - 1) 2 + (σ.parts.card - 1) +
      ∑ C ∈ σ.parts, Nat.choose C.card 2 ∧ T.Monic := by
  intro T
  have hprod_mon : (∏ C ∈ σ.parts, connGraphPoly C.card).Monic :=
    monic_prod_of_monic _ _ (fun C hC =>
      (connGraphPoly_monic_and_natDegree (σ.nonempty_of_mem_parts hC).card_pos).2)
  have hprod_deg : (∏ C ∈ σ.parts, connGraphPoly C.card).natDegree =
      ∑ C ∈ σ.parts, Nat.choose C.card 2 := by
    rw [natDegree_prod_of_monic _ _ (fun C hC =>
      (connGraphPoly_monic_and_natDegree (σ.nonempty_of_mem_parts hC).card_pos).2)]
    exact Finset.sum_congr rfl fun C hC =>
      (connGraphPoly_monic_and_natDegree (σ.nonempty_of_mem_parts hC).card_pos).1
  have hmon1 : (X ^ (σ.parts.card - 1) * ∏ C ∈ σ.parts, connGraphPoly C.card).Monic :=
    (monic_X_pow _).mul hprod_mon
  have hmon : T.Monic := (monic_X_pow _).mul hmon1
  have hdeg1 : (X ^ (σ.parts.card - 1) * ∏ C ∈ σ.parts, connGraphPoly C.card).natDegree =
      (σ.parts.card - 1) + ∑ C ∈ σ.parts, Nat.choose C.card 2 := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hprod_mon.ne_zero, natDegree_X_pow, hprod_deg]
  have hdeg : T.natDegree =
      Nat.choose (n - 1) 2 + (σ.parts.card - 1) + ∑ C ∈ σ.parts, Nat.choose C.card 2 := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hmon1.ne_zero, natDegree_X_pow, hdeg1, add_assoc]
  exact ⟨hdeg, hmon⟩

/-- Universal degree-drop bound for set partitions, for `n ≥ 1`:
`2 * ((r - 1) + ∑ C ∈ σ, C(|C|, 2)) + (r - 1) * (2n - 3 - (r - 1)) ≤ 2 * C(n, 2)` where `r = σ.parts.card`. -/
lemma partition_degree_drop_bound {n : ℕ} (hn : 1 ≤ n)
    (σ : Finpartition (Finset.univ : Finset (Fin n))) :
    let r := σ.parts.card
    (r - 1) * (2 * n - 3 - (r - 1)) +
      2 * ((r - 1) + ∑ C ∈ σ.parts, Nat.choose C.card 2) ≤ 2 * Nat.choose n 2 := by
  intro r
  have hr1 : 1 ≤ r := card_parts_pos hn σ
  have hrn : r ≤ n := by
    have hsum := sum_card_finpartition σ
    have hle : ∑ _C ∈ σ.parts, 1 ≤ ∑ C ∈ σ.parts, C.card :=
      Finset.sum_le_sum fun C hC => (σ.nonempty_of_mem_parts hC).card_pos
    simpa [r, hsum] using hle
  -- Write C.card = 1 + (C.card - 1) and apply sum_sq_le_sq_sum
  have hsum_card := sum_card_finpartition σ
  have hsum_b : ∑ C ∈ σ.parts, (C.card - 1) = n - r := by
    have h1 : (∑ C ∈ σ.parts, (C.card - 1)) + r = n := by
      calc (∑ C ∈ σ.parts, (C.card - 1)) + r
          = ∑ C ∈ σ.parts, ((C.card - 1) + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ = ∑ C ∈ σ.parts, C.card :=
            Finset.sum_congr rfl fun C hC => Nat.sub_add_cancel (σ.nonempty_of_mem_parts hC).card_pos
        _ = n := hsum_card
    omega
  have hsq : ∑ C ∈ σ.parts, (C.card - 1) * (C.card - 1) ≤ (n - r) * (n - r) := by
    rw [← hsum_b]
    exact sum_sq_le_sq_sum σ.parts (fun C => C.card - 1)
  have h2sum : 2 * (∑ C ∈ σ.parts, Nat.choose C.card 2) =
      ∑ C ∈ σ.parts, (C.card - 1) * (C.card - 1) + (n - r) := by
    rw [Finset.mul_sum, ← hsum_b, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro C hC
    have hc1 : 1 ≤ C.card := (σ.nonempty_of_mem_parts hC).card_pos
    have h2 : 2 * Nat.choose C.card 2 = C.card * (C.card - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self C.card).two_dvd
    rw [h2]
    zify [hc1]
    ring
  have h2n : 2 * Nat.choose n 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  rw [mul_add, h2sum, h2n]
  by_cases hr1_eq : r = 1
  · rw [hr1_eq] at hsq ⊢
    simp only [Nat.sub_self, zero_mul, mul_zero, zero_add] at hsq ⊢
    zify [(by omega : 1 ≤ n)] at hsq ⊢
    nlinarith
  · have hr2 : 2 ≤ r := by omega
    zify [hr1, hrn, (by omega : 1 ≤ n), (by omega : 3 ≤ 2 * n), (by omega : r - 1 ≤ 2 * n - 3)] at hsq ⊢
    nlinarith

/-- For `n ≥ 3` and any non-indiscrete partition `σ`, `(σ.parts.card - 1) + ∑ C ∈ σ, C(|C|, 2) < C(n, 2)`. -/
lemma partition_degree_lt_of_ne_indiscrete {n : ℕ} (hn : 3 ≤ n)
    (σ : Finpartition (Finset.univ : Finset (Fin n)))
    (hne : σ ≠ Finpartition.indiscrete (@Finset.univ_nonempty (Fin n) _ ⟨⟨0, by omega⟩⟩).ne_empty) :
    (σ.parts.card - 1) + ∑ C ∈ σ.parts, Nat.choose C.card 2 < Nat.choose n 2 := by
  have hr2 : 2 ≤ σ.parts.card := by
    by_contra hlt
    have hr1 : σ.parts.card = 1 := by
      have hpos := card_parts_pos (by omega) σ
      omega
    obtain ⟨C, hC⟩ := Finset.card_eq_one.mp hr1
    have hCeq : C = Finset.univ := by
      have hsup := σ.sup_parts
      rw [hC, Finset.sup_singleton] at hsup
      exact hsup
    apply hne
    ext D
    simp [hC, hCeq, Finpartition.indiscrete_parts]
  have hrn : σ.parts.card ≤ n := by
    have hsum := sum_card_finpartition σ
    have hle : ∑ _C ∈ σ.parts, 1 ≤ ∑ C ∈ σ.parts, C.card :=
      Finset.sum_le_sum fun C hC => (σ.nonempty_of_mem_parts hC).card_pos
    simpa [hsum] using hle
  have hbd := partition_degree_drop_bound (by omega) σ
  have hpos : 0 < (σ.parts.card - 1) * (2 * n - 3 - (σ.parts.card - 1)) := by
    apply Nat.mul_pos (by omega)
    omega
  omega

/-- Helper: `Nat.choose (n - 1) 2 + Nat.choose n 2 = (n - 1) ^ 2` for `n ≥ 1`. -/
lemma choose_pred_add_choose_eq_sq {n : ℕ} (hn : 1 ≤ n) :
    Nat.choose (n - 1) 2 + Nat.choose n 2 = (n - 1) ^ 2 := by
  have h2a : 2 * Nat.choose (n - 1) 2 = (n - 1) * (n - 2) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (n - 1)).two_dvd
  have h2b : 2 * Nat.choose n 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => decide
    | succ m =>
      simp only [Nat.add_sub_cancel] at h2a h2b ⊢
      have h2a' : 2 * Nat.choose (m + 1) 2 = (m + 1) * m := by
        simpa [show m + 2 - 2 = m by omega] using h2a
      nlinarith

/-- **(A1c) Degree `(n - 1)^2` and monicity for every trace-zero diagonal `d` when `n ≥ 3`.** -/
theorem prescribedDiagPoly_degree_and_monic {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n)
    (d : Fin n → K) (hd : (∑ i : Fin n, d i) = 0) :
    (prescribedDiagPoly d).degree = (((n - 1) ^ 2 : ℕ) : WithBot ℕ) ∧
      (prescribedDiagPoly d).Monic := by
  classical
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let σ0 : Finpartition (Finset.univ : Finset (Fin n)) := Finpartition.indiscrete Finset.univ_nonempty.ne_empty
  have hσ0_mem : σ0 ∈ Finset.univ.filter (fun σ => IsZeroSumPartition d σ) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun C hC => ?_⟩
    rw [Finpartition.indiscrete_parts, Finset.mem_singleton] at hC
    subst hC
    exact hd
  unfold prescribedDiagPoly
  rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hσ0_mem]
  have h0_info := partition_term_monic_and_natDegree σ0
  have h0_deg : (X ^ Nat.choose (n - 1) 2 * (X ^ (σ0.parts.card - 1) *
      ∏ C ∈ σ0.parts, connGraphPoly C.card)).natDegree = (n - 1) ^ 2 := by
    rw [h0_info.1]
    simp only [σ0, Finpartition.indiscrete_parts, Finset.card_singleton, Nat.sub_self, add_zero,
      Finset.sum_singleton, Finset.card_univ, Fintype.card_fin]
    exact choose_pred_add_choose_eq_sq (by omega)
  have hrest_deg : (∑ σ ∈ (Finset.univ.filter fun σ => IsZeroSumPartition d σ).erase σ0,
      X ^ Nat.choose (n - 1) 2 * (X ^ (σ.parts.card - 1) *
        ∏ C ∈ σ.parts, connGraphPoly C.card)).degree <
      (X ^ Nat.choose (n - 1) 2 * (X ^ (σ0.parts.card - 1) *
        ∏ C ∈ σ0.parts, connGraphPoly C.card)).degree := by
    rw [Polynomial.degree_eq_natDegree h0_info.2.ne_zero, h0_deg]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro σ hσ
    have hne : σ ≠ σ0 := (Finset.mem_erase.mp hσ).1
    have hinfo := partition_term_monic_and_natDegree σ
    rw [Polynomial.degree_eq_natDegree hinfo.2.ne_zero, hinfo.1]
    have hlt := partition_degree_lt_of_ne_indiscrete hn σ hne
    have hsq := choose_pred_add_choose_eq_sq (n := n) (by omega)
    have hlt_nat : Nat.choose (n - 1) 2 + (σ.parts.card - 1) +
        ∑ C ∈ σ.parts, Nat.choose C.card 2 < (n - 1) ^ 2 := by
      omega
    exact WithBot.coe_lt_coe.mpr hlt_nat
  refine ⟨?_, Polynomial.Monic.add_of_left h0_info.2 hrest_deg⟩
  rw [Polynomial.degree_add_eq_left_of_degree_lt hrest_deg,
    Polynomial.degree_eq_natDegree h0_info.2.ne_zero, h0_deg]

theorem zeroDiagPoly_degree_and_monic {n : ℕ} (hn : 3 ≤ n) :
    (zeroDiagPoly n).degree = (((n - 1) ^ 2 : ℕ) : WithBot ℕ) ∧
      (zeroDiagPoly n).Monic := by
  classical
  have heq : zeroDiagPoly n = prescribedDiagPoly (fun _ : Fin n => (0 : ℚ)) := by
    unfold zeroDiagPoly prescribedDiagPoly
    congr 1
    have hfilt : (Finset.univ.filter fun σ : Finpartition (Finset.univ : Finset (Fin n)) =>
        IsZeroSumPartition (fun _ : Fin n => (0 : ℚ)) σ) = Finset.univ := by
      ext σ; simp [IsZeroSumPartition]
    rw [hfilt]
  rw [heq]
  exact prescribedDiagPoly_degree_and_monic hn (fun _ : Fin n => (0 : ℚ)) (by simp)

/-- **(A1d) Exact low-degree valuation `C(n-1, 2)` and lowest coefficient `(-1)^(n-1) (n-1)!`** for
`n ≥ 1` and every trace-zero `d`. -/
theorem prescribedDiagPoly_lowest_coeff {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (d : Fin n → K) (hd : (∑ i : Fin n, d i) = 0) :
    (∀ k < Nat.choose (n - 1) 2, (prescribedDiagPoly d).coeff k = 0) ∧
      (prescribedDiagPoly d).coeff (Nat.choose (n - 1) 2) =
        (-1 : ℤ) ^ (n - 1) * (Nat.factorial (n - 1) : ℤ) := by
  classical
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let Q : Polynomial ℤ :=
    ∑ σ : Finpartition (Finset.univ : Finset (Fin n)) with IsZeroSumPartition d σ,
      X ^ (σ.parts.card - 1) * ∏ C ∈ σ.parts, connGraphPoly C.card
  have hP : prescribedDiagPoly d = X ^ Nat.choose (n - 1) 2 * Q := rfl
  constructor
  · intro k hk
    rw [hP, coeff_X_pow_mul']
    exact if_neg (not_le.mpr hk)
  · rw [hP, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero]
    let σ0 : Finpartition (Finset.univ : Finset (Fin n)) := Finpartition.indiscrete Finset.univ_nonempty.ne_empty
    have hσ0_mem : σ0 ∈ Finset.univ.filter (fun σ => IsZeroSumPartition d σ) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun C hC => ?_⟩
      rw [Finpartition.indiscrete_parts, Finset.mem_singleton] at hC
      subst hC; exact hd
    unfold Q
    rw [← Finset.add_sum_erase _ _ hσ0_mem, Polynomial.eval_add, Polynomial.eval_finsetSum]
    have hrest0 : ∑ σ ∈ (Finset.univ.filter fun σ => IsZeroSumPartition d σ).erase σ0,
        Polynomial.eval 0 (X ^ (σ.parts.card - 1) * ∏ C ∈ σ.parts, connGraphPoly C.card) = 0 := by
      apply Finset.sum_eq_zero
      intro σ hσ
      have hne : σ ≠ σ0 := (Finset.mem_erase.mp hσ).1
      have hr2 : 2 ≤ σ.parts.card := by
        by_contra hlt
        have hr1 : σ.parts.card = 1 := by have := card_parts_pos hn σ; omega
        obtain ⟨C, hC⟩ := Finset.card_eq_one.mp hr1
        have hCeq : C = Finset.univ := by
          have hsup := σ.sup_parts; rw [hC, Finset.sup_singleton] at hsup; exact hsup
        apply hne; ext D; simp [σ0, hC, hCeq, Finpartition.indiscrete_parts]
      have hpos : σ.parts.card - 1 ≠ 0 := by omega
      simp [Polynomial.eval_mul, Polynomial.eval_pow, zero_pow hpos]
    rw [hrest0, add_zero]
    simp only [σ0, Finpartition.indiscrete_parts, Finset.card_singleton, Nat.sub_self, pow_zero,
      one_mul, Finset.prod_singleton, Finset.card_univ, Fintype.card_fin]
    exact connGraphPoly_eval_zero hn

/-- **(A1d) Evaluation at `X = 1`,** for `n ≥ 1` and trace-zero `d`: `P_d(1) = 1` iff `d = 0`,
else `0`. -/
theorem prescribedDiagPoly_eval_one {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (d : Fin n → K) (hd : (∑ i : Fin n, d i) = 0) :
    open Classical in
    (prescribedDiagPoly d).eval 1 = if d = 0 then 1 else 0 := by
  classical
  unfold prescribedDiagPoly
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul,
    Polynomial.eval_finsetSum]
  let σDisc : Finpartition (Finset.univ : Finset (Fin n)) := ⊥
  have hterm : ∀ σ : Finpartition (Finset.univ : Finset (Fin n)),
      Polynomial.eval 1 (X ^ (σ.parts.card - 1) * ∏ C ∈ σ.parts, connGraphPoly C.card) =
        if σ = σDisc then 1 else 0 := by
    intro σ
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul,
      Polynomial.eval_prod]
    by_cases hσ : σ = σDisc
    · subst hσ
      rw [if_pos rfl]
      apply Finset.prod_eq_one
      intro C hC
      rw [Finpartition.parts_bot, Finset.mem_map] at hC
      rcases hC with ⟨i, _, rfl⟩
      simp [connGraphPoly_one]
    · rw [if_neg hσ]
      have hex : ∃ C ∈ σ.parts, C.card ≠ 1 := by
        by_contra hall
        push Not at hall
        apply hσ
        ext C
        simp only [σDisc, Finpartition.parts_bot, Finset.mem_map, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hC
          obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (hall C hC)
          exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩
          have hi : i ∈ Finset.univ := Finset.mem_univ i
          rw [← σ.sup_parts, Finset.mem_sup] at hi
          rcases hi with ⟨D, hD, hiD⟩
          obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (hall D hD)
          dsimp only [id_eq] at hiD
          rw [Finset.mem_singleton] at hiD
          subst hiD
          exact hD
      rcases hex with ⟨C0, hC0, hne1⟩
      apply Finset.prod_eq_zero hC0
      rw [connGraphPoly_eval_one (σ.nonempty_of_mem_parts hC0).card_pos, if_neg hne1]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  by_cases hd0 : d = 0
  · subst hd0
    rw [if_pos rfl, if_pos]
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun C _ => by simp⟩
  · rw [if_neg hd0, if_neg]
    intro hmem
    rw [Finset.mem_filter] at hmem
    apply hd0
    ext i
    have hi : ({i} : Finset (Fin n)) ∈ σDisc.parts := by
      rw [Finpartition.mem_bot_iff]
      exact ⟨i, Finset.mem_univ i, rfl⟩
    simpa using hmem.2 {i} hi

/-- Helper: partition of `Fin n` (`n ≥ 2`) into `{i}` and `univ.erase i` (`type (n - 1, 1)`). -/
def singletonSplitPartition {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    Finpartition (Finset.univ : Finset (Fin n)) where
  parts := {{i}, Finset.univ.erase i}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    dsimp only [Function.onFun, id_eq]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · simp
    · simp [Disjoint.symm]
    · exact absurd rfl hab
  sup_parts := by
    ext x
    simp only [Finset.sup_insert, Finset.sup_singleton, id_eq, Finset.sup_eq_union,
      Finset.mem_union, Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, and_true, iff_true]
    exact em (x = i)
  bot_notMem := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.bot_eq_empty]
    rintro (h1 | h2)
    · exact Finset.singleton_ne_empty i h1.symm
    · have hcard : (Finset.univ.erase i).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      rw [← h2, Finset.card_empty] at hcard
      omega

/-- For `n ≥ 4`, every partition `σ` that is neither indiscrete nor a `singletonSplitPartition i`
has degree drop at least `2 * n - 5` (i.e.
`(σ.parts.card - 1) + ∑ C ∈ σ, C(|C|, 2) + (2 * n - 5) ≤ C(n, 2)`). -/
lemma partition_degree_drop_ge {n : ℕ} (hn : 4 ≤ n)
    (σ : Finpartition (Finset.univ : Finset (Fin n)))
    (hne0 : σ ≠ Finpartition.indiscrete (@Finset.univ_nonempty (Fin n) _ ⟨⟨0, by omega⟩⟩).ne_empty)
    (hne1 : ∀ i : Fin n, σ ≠ singletonSplitPartition (by omega) i) :
    (σ.parts.card - 1) + (∑ C ∈ σ.parts, Nat.choose C.card 2) + (2 * n - 5) ≤ Nat.choose n 2 := by
  have hrn : σ.parts.card ≤ n := by
    have hsum := sum_card_finpartition σ
    have hle : ∑ _C ∈ σ.parts, 1 ≤ ∑ C ∈ σ.parts, C.card :=
      Finset.sum_le_sum fun C hC => (σ.nonempty_of_mem_parts hC).card_pos
    simpa [hsum] using hle
  have hr2 : 2 ≤ σ.parts.card := by
    by_contra hlt
    have hr1 : σ.parts.card = 1 := by have := card_parts_pos (by omega) σ; omega
    obtain ⟨C, hC⟩ := Finset.card_eq_one.mp hr1
    have hCeq : C = Finset.univ := by
      have hsup := σ.sup_parts; rw [hC, Finset.sup_singleton] at hsup; exact hsup
    apply hne0; ext D; simp [hC, hCeq, Finpartition.indiscrete_parts]
  by_cases hr_eq2 : σ.parts.card = 2
  · obtain ⟨A, B, hAB, hparts⟩ := Finset.card_eq_two.mp hr_eq2
    have hA_mem : A ∈ σ.parts := by rw [hparts]; simp
    have hB_mem : B ∈ σ.parts := by rw [hparts]; simp
    have hsumAB : A.card + B.card = n := by
      have hs := sum_card_finpartition σ
      rw [hparts, Finset.sum_pair hAB] at hs
      exact hs
    have hA2 : 2 ≤ A.card := by
      by_contra hlt
      have hA1 : A.card = 1 := by have := (σ.nonempty_of_mem_parts hA_mem).card_pos; omega
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hA1
      have hBeq : B = Finset.univ.erase i := by
        ext x
        have hdisj : Disjoint ({i} : Finset (Fin n)) B := σ.disjoint hA_mem hB_mem hAB
        have hsup : ({i} : Finset (Fin n)) ∪ B = Finset.univ := by
          have := σ.sup_parts
          simp only [hparts, Finset.sup_insert, Finset.sup_singleton, id_eq,
            Finset.sup_eq_union] at this
          exact this
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · intro hx hxi
          rw [hxi] at hx
          exact Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self i) hx
        · intro hne
          have hmem : x ∈ ({i} : Finset (Fin n)) ∪ B := by rw [hsup]; exact Finset.mem_univ x
          rw [Finset.mem_union, Finset.mem_singleton] at hmem
          exact hmem.resolve_left hne
      apply hne1 i
      ext D; simp [singletonSplitPartition, hparts, hBeq]
    have hB2 : 2 ≤ B.card := by
      by_contra hlt
      have hB1 : B.card = 1 := by have := (σ.nonempty_of_mem_parts hB_mem).card_pos; omega
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hB1
      have hAeq : A = Finset.univ.erase i := by
        ext x
        have hdisj : Disjoint A ({i} : Finset (Fin n)) := σ.disjoint hA_mem hB_mem hAB
        have hsup : A ∪ ({i} : Finset (Fin n)) = Finset.univ := by
          have := σ.sup_parts
          simp only [hparts, Finset.sup_insert, Finset.sup_singleton, id_eq,
            Finset.sup_eq_union] at this
          exact this
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · intro hx hxi
          rw [hxi] at hx
          exact Finset.disjoint_right.mp hdisj (Finset.mem_singleton_self i) hx
        · intro hne
          have hmem : x ∈ A ∪ ({i} : Finset (Fin n)) := by rw [hsup]; exact Finset.mem_univ x
          rw [Finset.mem_union, Finset.mem_singleton] at hmem
          exact hmem.resolve_right hne
      apply hne1 i
      ext D; simp [singletonSplitPartition, hparts, hAeq, Finset.pair_comm]
    rw [hr_eq2, hparts, Finset.sum_pair hAB]
    have h2A : 2 * Nat.choose A.card 2 = A.card * (A.card - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self A.card).two_dvd
    have h2B : 2 * Nat.choose B.card 2 = B.card * (B.card - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self B.card).two_dvd
    have h2n : 2 * Nat.choose n 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    zify [(by omega : 1 ≤ A.card), (by omega : 1 ≤ B.card), (by omega : 1 ≤ n),
      (by omega : 5 ≤ 2 * n)] at h2A h2B h2n hsumAB hA2 hB2 ⊢
    nlinarith
  · -- r ≥ 3: (r - 1) * (2n - 3 - (r - 1)) ≥ 2 * (2n - 5) for 3 ≤ r ≤ n and n ≥ 4
    have hr3 : 3 ≤ σ.parts.card := by omega
    have hbd := partition_degree_drop_bound (by omega) σ
    have hquad : 2 * (2 * n - 5) ≤ (σ.parts.card - 1) * (2 * n - 3 - (σ.parts.card - 1)) := by
      set t := σ.parts.card - 1
      have ht2 : 2 ≤ t := by omega
      have htn : t ≤ n - 1 := by omega
      have h3 : 3 ≤ 2 * n := by omega
      have h5 : 5 ≤ 2 * n := by omega
      have h1 : 1 ≤ n := by omega
      have ht3 : t ≤ 2 * n - 3 := by omega
      zify [h1, h3, h5, ht3] at hn ht2 htn ⊢
      nlinarith [mul_nonneg (sub_nonneg.mpr ht2) (sub_nonneg.mpr htn)]
    omega

/-- For `n ≥ 4` and trace-zero `d`, `P_d` is the indiscrete term, plus one two-block term of
type `(n - 1, 1)` for each zero entry of `d`, plus a remainder of degree at most
`(n - 1) ^ 2 - (2 * n - 5)`. -/
lemma prescribedDiagPoly_top_decomposition {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    (d : Fin n → K) (hd : (∑ i : Fin n, d i) = 0) :
    open Classical in
    ∃ R : Polynomial ℤ,
      prescribedDiagPoly d = X ^ Nat.choose (n - 1) 2 * connGraphPoly n +
        ((Finset.univ.filter fun i : Fin n => d i = 0).card : Polynomial ℤ) *
          (X ^ (Nat.choose (n - 1) 2 + 1) * connGraphPoly (n - 1)) + R ∧
      R.natDegree ≤ (n - 1) ^ 2 - (2 * n - 5) := by
  classical
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let σ0 : Finpartition (Finset.univ : Finset (Fin n)) := Finpartition.indiscrete Finset.univ_nonempty.ne_empty
  let ZIdx := Finset.univ.filter fun i : Fin n => d i = 0
  let SplitParts : Finset (Finpartition (Finset.univ : Finset (Fin n))) :=
    ZIdx.image (singletonSplitPartition (by omega))
  have hsplit_inj : Function.Injective (singletonSplitPartition (n := n) (by omega)) := by
    intro i j h
    have hmem : ({i} : Finset (Fin n)) ∈ (singletonSplitPartition (by omega) j).parts := by
      rw [← h]; simp [singletonSplitPartition]
    simp only [singletonSplitPartition, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact Finset.singleton_injective h1
    · have hc := congrArg Finset.card h2
      rw [Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, Fintype.card_fin] at hc
      omega
  have hsplit_ne0 : ∀ i : Fin n, singletonSplitPartition (by omega) i ≠ σ0 := by
    intro i h
    have hc := congrArg (fun σ => σ.parts.card) h
    have h2 : (singletonSplitPartition (by omega) i).parts.card = 2 := by
      unfold singletonSplitPartition
      dsimp only
      apply Finset.card_pair
      intro heq
      have hcard := congrArg Finset.card heq
      rw [Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin] at hcard
      omega
    have h1 : σ0.parts.card = 1 := by simp [σ0, Finpartition.indiscrete_parts]
    omega
  -- Split the sum in prescribedDiagPoly d into: σ0, SplitParts, and Rest
  let ZeroParts := Finset.univ.filter fun σ : Finpartition (Finset.univ : Finset (Fin n)) =>
    IsZeroSumPartition d σ
  have hσ0_mem : σ0 ∈ ZeroParts := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun C hC => ?_⟩
    rw [Finpartition.indiscrete_parts, Finset.mem_singleton] at hC
    subst hC; exact hd
  have hSplit_sub : SplitParts ⊆ ZeroParts.erase σ0 := by
    intro σ hσ
    rw [Finset.mem_image] at hσ
    rcases hσ with ⟨i, hi, rfl⟩
    have hdi : d i = 0 := (Finset.mem_filter.mp hi).2
    rw [Finset.mem_erase, Finset.mem_filter]
    refine ⟨hsplit_ne0 i, Finset.mem_univ _, fun C hC => ?_⟩
    simp only [singletonSplitPartition, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · simp [hdi]
    · have hadd := Finset.add_sum_erase Finset.univ d (Finset.mem_univ i)
      rw [hdi, zero_add, hd] at hadd
      exact hadd
  let Term (σ : Finpartition (Finset.univ : Finset (Fin n))) : Polynomial ℤ :=
    X ^ Nat.choose (n - 1) 2 * (X ^ (σ.parts.card - 1) * ∏ C ∈ σ.parts, connGraphPoly C.card)
  have hP_split : prescribedDiagPoly d =
      Term σ0 + (∑ σ ∈ SplitParts, Term σ) +
        ∑ σ ∈ (ZeroParts.erase σ0) \ SplitParts, Term σ := by
    unfold prescribedDiagPoly
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hσ0_mem]
    rw [← Finset.sum_sdiff hSplit_sub]
    ring
  -- Check Term σ0 = X^(C(n-1, 2)) * c_n(X)
  have hTerm0 : Term σ0 = X ^ Nat.choose (n - 1) 2 * connGraphPoly n := by
    simp [Term, σ0, Finpartition.indiscrete_parts]
  -- Check Term (singletonSplitPartition i) = X^(C(n-1, 2) + 1) * c_{n-1}(X)
  have hTermSplit : ∀ i : Fin n,
      Term (singletonSplitPartition (by omega) i) =
        X ^ (Nat.choose (n - 1) 2 + 1) * connGraphPoly (n - 1) := by
    intro i
    have hne : ({i} : Finset (Fin n)) ≠ Finset.univ.erase i := by
      intro heq
      have hcard := congrArg Finset.card heq
      rw [Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin] at hcard
      omega
    have hcard_er : (Finset.univ.erase i).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    unfold Term singletonSplitPartition
    dsimp only
    rw [Finset.card_pair hne, Finset.prod_pair hne, Finset.card_singleton, connGraphPoly_one,
      one_mul, hcard_er, pow_add, pow_one]
    ring
  have hsum_split : ∑ σ ∈ SplitParts, Term σ =
      (ZIdx.card : Polynomial ℤ) * (X ^ (Nat.choose (n - 1) 2 + 1) * connGraphPoly (n - 1)) := by
    rw [Finset.sum_image (fun a _ b _ h => hsplit_inj h)]
    simp_rw [hTermSplit, Finset.sum_const, nsmul_eq_mul]
  -- Every σ in Rest has natDegree ≤ (n - 1)^2 - (2 * n - 5)
  have hRest_deg : ∀ σ ∈ (ZeroParts.erase σ0) \ SplitParts,
      (Term σ).natDegree ≤ (n - 1) ^ 2 - (2 * n - 5) := by
    intro σ hσ
    rw [Finset.mem_sdiff, Finset.mem_erase] at hσ
    have hne0 : σ ≠ σ0 := hσ.1.1
    have hne1 : ∀ i : Fin n, σ ≠ singletonSplitPartition (by omega) i := by
      intro i hi
      apply hσ.2
      rw [Finset.mem_image]
      have hzero : IsZeroSumPartition d σ := (Finset.mem_filter.mp hσ.1.2).2
      have hdi : d i = 0 := by
        have hmem : ({i} : Finset (Fin n)) ∈ σ.parts := by rw [hi]; simp [singletonSplitPartition]
        simpa using hzero {i} hmem
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩, hi.symm⟩
    have hdrop := partition_degree_drop_ge hn σ hne0 hne1
    have hdeg := (partition_term_monic_and_natDegree σ).1
    have hsq := choose_pred_add_choose_eq_sq (n := n) (by omega)
    dsimp only [Term]
    rw [hdeg]
    omega
  exact ⟨_, by rw [hP_split, hTerm0, hsum_split], natDegree_sum_le_of_forall_le _ _ hRest_deg⟩

/-- **(A1d) Top-degree spectral gap for `n ≥ 4` and trace-zero `d`:** the `n - 3` coefficients below
`(n - 1)^2` vanish, and the coefficient of `X^((n - 1)^2 - (n - 2))` equals the number of zero
entries of `d`. -/
theorem prescribedDiagPoly_spectral_gap {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    (d : Fin n → K) (hd : (∑ i : Fin n, d i) = 0) :
    open Classical in
    (∀ j : ℕ, 1 ≤ j → j ≤ n - 3 →
      (prescribedDiagPoly d).coeff ((n - 1) ^ 2 - j) = 0) ∧
      (prescribedDiagPoly d).coeff ((n - 1) ^ 2 - (n - 2)) =
        ((Finset.univ.filter fun i : Fin n => d i = 0).card : ℤ) := by
  classical
  obtain ⟨R, hP, hR⟩ := prescribedDiagPoly_top_decomposition hn d hd
  set z := (Finset.univ.filter fun i : Fin n => d i = 0).card with hz
  have hsq := choose_pred_add_choose_eq_sq (n := n) (by omega)
  have hrec_ch : Nat.choose n 2 = Nat.choose (n - 1) 2 + (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [Nat.choose_succ_succ]; ring
  have hdeg_split_term : (X ^ (Nat.choose (n - 1) 2 + 1) * connGraphPoly (n - 1)).natDegree =
      (n - 1) ^ 2 - (n - 2) := by
    have h1 := connGraphPoly_monic_and_natDegree (m := n - 1) (by omega)
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) h1.2.ne_zero, natDegree_X_pow, h1.1]
    omega
  have hmon_split_term : (X ^ (Nat.choose (n - 1) 2 + 1) * connGraphPoly (n - 1)).Monic :=
    (monic_X_pow _).mul (connGraphPoly_monic_and_natDegree (m := n - 1) (by omega)).2
  constructor
  · intro j hj1 hjm3
    rw [hP, coeff_add, coeff_add]
    have hc0 : (X ^ Nat.choose (n - 1) 2 * connGraphPoly n).coeff ((n - 1) ^ 2 - j) = 0 := by
      rw [coeff_X_pow_mul', if_pos (by omega)]
      have hidx : (n - 1) ^ 2 - j - Nat.choose (n - 1) 2 = Nat.choose n 2 - j := by omega
      rw [hidx]
      exact (connGraphPoly_top_gap (by omega)).1 j hj1 (by omega)
    have hc1 : ((z : Polynomial ℤ) *
        (X ^ (Nat.choose (n - 1) 2 + 1) * connGraphPoly (n - 1))).coeff ((n - 1) ^ 2 - j) = 0 := by
      rw [show (z : Polynomial ℤ) = C (z : ℤ) by simp, coeff_C_mul]
      rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg_split_term]; omega), mul_zero]
    have hc2 : R.coeff ((n - 1) ^ 2 - j) = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hR (by omega))
    rw [hc0, hc1, hc2, add_zero, add_zero]
  · rw [hP, coeff_add, coeff_add]
    have hc0 : (X ^ Nat.choose (n - 1) 2 * connGraphPoly n).coeff ((n - 1) ^ 2 - (n - 2)) = 0 := by
      rw [coeff_X_pow_mul', if_pos (by omega)]
      have hidx : (n - 1) ^ 2 - (n - 2) - Nat.choose (n - 1) 2 = Nat.choose n 2 - (n - 2) := by omega
      rw [hidx]
      exact (connGraphPoly_top_gap (by omega)).1 (n - 2) (by omega) le_rfl
    have hc1 : ((z : Polynomial ℤ) *
        (X ^ (Nat.choose (n - 1) 2 + 1) * connGraphPoly (n - 1))).coeff ((n - 1) ^ 2 - (n - 2)) =
        (z : ℤ) := by
      rw [show (z : Polynomial ℤ) = C (z : ℤ) by simp, coeff_C_mul,
        ← hdeg_split_term, ← Polynomial.leadingCoeff, hmon_split_term.leadingCoeff, mul_one]
    have hc2 : R.coeff ((n - 1) ^ 2 - (n - 2)) = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hR (by omega))
    rw [hc0, hc1, hc2, zero_add, add_zero]

/-- The coefficient just below the spectral gap: for `n ≥ 5` the coefficient of
`X^((n - 1)^2 - (n - 1))` in `P_d` is `-n`, whatever the zero-sum diagonal `d`. -/
theorem prescribedDiagPoly_next_coeff {K : Type*} [Field K] {n : ℕ} (hn : 5 ≤ n)
    (d : Fin n → K) (hd : (∑ i : Fin n, d i) = 0) :
    (prescribedDiagPoly d).coeff ((n - 1) ^ 2 - (n - 1)) = -(n : ℤ) := by
  classical
  obtain ⟨R, hP, hR⟩ := prescribedDiagPoly_top_decomposition (by omega) d hd
  set z := (Finset.univ.filter fun i : Fin n => d i = 0).card with hz
  have hsq := choose_pred_add_choose_eq_sq (n := n) (by omega)
  have hrec_ch : Nat.choose n 2 = Nat.choose (n - 1) 2 + (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [Nat.choose_succ_succ]; ring
  have hch : 1 ≤ Nat.choose (n - 1) 2 := Nat.choose_pos (by omega)
  have hbig : n ≤ (n - 1) ^ 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith
  rw [hP, coeff_add, coeff_add]
  have hc0 : (X ^ Nat.choose (n - 1) 2 * connGraphPoly n).coeff ((n - 1) ^ 2 - (n - 1)) =
      -(n : ℤ) := by
    rw [coeff_X_pow_mul', if_pos (by omega)]
    have hidx : (n - 1) ^ 2 - (n - 1) - Nat.choose (n - 1) 2 = Nat.choose n 2 - (n - 1) := by omega
    rw [hidx]
    exact (connGraphPoly_top_gap (by omega)).2
  have hc1 : ((z : Polynomial ℤ) *
      (X ^ (Nat.choose (n - 1) 2 + 1) * connGraphPoly (n - 1))).coeff ((n - 1) ^ 2 - (n - 1)) =
      0 := by
    rw [show (z : Polynomial ℤ) = C (z : ℤ) by simp, coeff_C_mul, coeff_X_pow_mul',
      if_pos (by omega)]
    have hidx : (n - 1) ^ 2 - (n - 1) - (Nat.choose (n - 1) 2 + 1) =
        Nat.choose (n - 1) 2 - 1 := by omega
    rw [hidx, (connGraphPoly_top_gap (m := n - 1) (by omega)).1 1 le_rfl (by omega), mul_zero]
  have hc2 : R.coeff ((n - 1) ^ 2 - (n - 1)) = 0 :=
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hR (by omega))
  rw [hc0, hc1, hc2, add_zero, add_zero]

/-! ### Part 3: Exponential-Formula Recurrence for `zeroDiagPoly` and Explicit `Z_1..Z_4` -/

/-- Auxiliary sequence `A_n(X) = ∑_{σ ∈ Π_n} X^|σ| ∏_{C ∈ σ} c_{|C|}(X)`. -/
noncomputable def zeroDiagAux (n : ℕ) : Polynomial ℤ :=
  ∑ σ : Finpartition (Finset.univ : Finset (Fin n)),
    X ^ σ.parts.card * ∏ C ∈ σ.parts, connGraphPoly C.card

lemma X_mul_zeroDiagPoly (n : ℕ) (hn : 1 ≤ n) :
    X * zeroDiagPoly n = X ^ Nat.choose (n - 1) 2 * zeroDiagAux n := by
  unfold zeroDiagPoly zeroDiagAux
  rw [← mul_assoc, mul_comm X, mul_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  have hr : 1 ≤ σ.parts.card := card_parts_pos hn σ
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hr]

lemma zeroDiagAux_zero : zeroDiagAux 0 = 1 := by
  unfold zeroDiagAux
  have huniv : (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 0)))) = {⊥} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext C
    simp only [Finpartition.parts_bot, Finset.univ_eq_empty_iff.mpr inferInstance,
      Finset.map_empty, Finset.notMem_empty, iff_false]
    intro hC
    obtain ⟨x, _⟩ := σ.nonempty_of_mem_parts hC
    exact Fin.elim0 x
  rw [huniv, Finset.sum_singleton]
  have hparts : (⊥ : Finpartition (Finset.univ : Finset (Fin 0))).parts = ∅ := by
    rw [Finpartition.parts_bot]
    simp
  simp [hparts]

/-- Exponential-formula recurrence:
`A_n(X) = ∑_{k=1}^n C(n - 1, k - 1) * X * c_k(X) * A_{n - k}(X)` for all `n ≥ 1`. -/
theorem zeroDiagAux_recurrence {n : ℕ} (hn : 1 ≤ n) :
    zeroDiagAux n =
      ∑ k ∈ Finset.Icc 1 n,
        (Nat.choose (n - 1) (k - 1) : Polynomial ℤ) *
          X * connGraphPoly k * zeroDiagAux (n - k) := by
  classical
  let v0 : Fin n := ⟨0, by omega⟩
  -- For any partition σ of Fin n, let block0 σ be the unique block containing v0!
  let block0 : Finpartition (Finset.univ : Finset (Fin n)) → Finset (Fin n) := fun σ =>
    σ.part v0
  have hmem0 : ∀ σ : Finpartition (Finset.univ : Finset (Fin n)), v0 ∈ block0 σ := fun σ =>
    σ.mem_part (Finset.mem_univ v0)
  have hpart0 : ∀ σ : Finpartition (Finset.univ : Finset (Fin n)), block0 σ ∈ σ.parts := fun σ =>
    (σ.part_mem).mpr (Finset.mem_univ v0)
  unfold zeroDiagAux
  rw [← Finset.sum_fiberwise_of_maps_to (g := block0)
    (t := Finset.univ.filter fun C : Finset (Fin n) => v0 ∈ C)]
  · have hfib : ∀ C ∈ (Finset.univ.filter fun C : Finset (Fin n) => v0 ∈ C),
        (∑ σ : Finpartition (Finset.univ : Finset (Fin n)) with block0 σ = C,
          X ^ σ.parts.card * ∏ B ∈ σ.parts, connGraphPoly B.card) =
        X * connGraphPoly C.card * zeroDiagAux (n - C.card) := by
      intro C hC
      have hv0C : v0 ∈ C := (Finset.mem_filter.mp hC).2
      let k := C.card
      have hcardR : (Finset.univ \ C).card = n - k := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      let eR : {u : Fin n // u ∈ Finset.univ \ C} ≃ Fin (n - k) :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcardR])
      -- Map Finset (Fin (n - k)) to Finset (Fin n) subset of univ \ C
      let liftSet (S : Finset (Fin (n - k))) : Finset (Fin n) :=
        S.image (fun a => (eR.symm a).1)
      let dropSet (B : Finset (Fin n)) (hB : B ⊆ Finset.univ \ C) : Finset (Fin (n - k)) :=
        B.attach.image (fun x => eR ⟨x.1, hB x.2⟩)
      have hlift_card : ∀ S : Finset (Fin (n - k)), (liftSet S).card = S.card := fun S =>
        Finset.card_image_of_injective S (Subtype.val_injective.comp eR.symm.injective)
      -- Bijection {σ // block0 σ = C} ≃ Finpartition (Finset.univ : Finset (Fin (n - k)))
      let Φ : {σ : Finpartition (Finset.univ : Finset (Fin n)) // block0 σ = C} ≃
          Finpartition (Finset.univ : Finset (Fin (n - k))) :=
        { toFun := fun ⟨σ, hσ⟩ =>
            have hCmem : C ∈ σ.parts := hσ ▸ hpart0 σ
            { parts := (σ.parts.erase C).attach.image fun B : ↥(σ.parts.erase C) =>
                have hBsub : B.1 ⊆ Finset.univ \ C := by
                  intro x hx
                  have hne : B.1 ≠ C := (Finset.mem_erase.mp B.2).1
                  have hBmem : B.1 ∈ σ.parts := (Finset.mem_erase.mp B.2).2
                  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
                    fun hxC => Finset.disjoint_left.mp (σ.disjoint hBmem hCmem hne) hx hxC⟩
                dropSet B.1 hBsub
              supIndep := by
                rw [Finset.supIndep_iff_pairwiseDisjoint]
                intro s1 hs1 s2 hs2 hne
                rw [Finset.mem_coe, Finset.mem_image] at hs1 hs2
                rcases hs1 with ⟨B1, _, rfl⟩
                rcases hs2 with ⟨B2, _, rfl⟩
                have hBne : B1.1 ≠ B2.1 := fun h => hne (by
                  have hB : B1 = B2 := Subtype.ext h
                  subst hB
                  rfl)
                dsimp only [Function.onFun, id_eq]
                rw [Finset.disjoint_left]
                intro a ha1 ha2
                rw [Finset.mem_image] at ha1 ha2
                rcases ha1 with ⟨x1, _, hx1⟩
                rcases ha2 with ⟨x2, _, hx2⟩
                have hx : x1.1 = x2.1 := congrArg Subtype.val (eR.injective (hx1.trans hx2.symm))
                exact Finset.disjoint_left.mp
                  (σ.disjoint (Finset.mem_erase.mp B1.2).2 (Finset.mem_erase.mp B2.2).2 hBne)
                  x1.2 (hx ▸ x2.2)
              sup_parts := by
                ext a
                simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_attach, true_and,
                  Subtype.exists, id_eq, Finset.mem_univ, iff_true]
                let x := (eR.symm a).1
                have hx_notC : x ∉ C := (Finset.mem_sdiff.mp (eR.symm a).2).2
                let B := σ.part x
                have hBmem : B ∈ σ.parts := (σ.part_mem).mpr (Finset.mem_univ x)
                have hxB : x ∈ B := σ.mem_part (Finset.mem_univ x)
                have hBne : B ≠ C := fun h => hx_notC (h ▸ hxB)
                refine ⟨_, ⟨B, Finset.mem_erase.mpr ⟨hBne, hBmem⟩, rfl⟩, ?_⟩
                rw [Finset.mem_image]
                exact ⟨⟨x, hxB⟩, Finset.mem_attach _ _, by simp [x]⟩
              bot_notMem := by
                rw [Finset.mem_image]
                rintro ⟨B, _, hBemp⟩
                obtain ⟨x, hx⟩ := σ.nonempty_of_mem_parts (Finset.mem_erase.mp B.2).2
                have hBsub : B.1 ⊆ Finset.univ \ C := by
                  intro y hy
                  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ y,
                    fun hyC => Finset.disjoint_left.mp
                      (σ.disjoint (Finset.mem_erase.mp B.2).2 hCmem (Finset.mem_erase.mp B.2).1) hy hyC⟩
                have hmem : eR ⟨x, hBsub hx⟩ ∈ dropSet B.1 hBsub :=
                  Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
                dsimp only at hBemp
                rw [hBemp] at hmem
                exact Finset.notMem_empty _ hmem }
          invFun := fun τ =>
            let σ : Finpartition (Finset.univ : Finset (Fin n)) :=
              { parts := insert C (τ.parts.image liftSet)
                supIndep := by
                  rw [Finset.supIndep_iff_pairwiseDisjoint]
                  intro A hA B hB hne
                  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hA hB
                  dsimp only [Function.onFun, id_eq]
                  rcases hA with rfl | ⟨S1, hS1, rfl⟩ <;> rcases hB with rfl | ⟨S2, hS2, rfl⟩
                  · exact absurd rfl hne
                  · rw [Finset.disjoint_right]
                    intro x hx
                    rw [Finset.mem_image] at hx
                    rcases hx with ⟨a, _, rfl⟩
                    exact (Finset.mem_sdiff.mp (eR.symm a).2).2
                  · rw [Finset.disjoint_left]
                    intro x hx
                    rw [Finset.mem_image] at hx
                    rcases hx with ⟨a, _, rfl⟩
                    exact (Finset.mem_sdiff.mp (eR.symm a).2).2
                  · have hSne : S1 ≠ S2 := fun h => hne (by rw [h])
                    rw [Finset.disjoint_left]
                    intro x hx1 hx2
                    rw [Finset.mem_image] at hx1 hx2
                    rcases hx1 with ⟨a1, ha1, rfl⟩
                    rcases hx2 with ⟨a2, ha2, hax⟩
                    have haeq : a1 = a2 := eR.symm.injective (Subtype.ext hax.symm)
                    exact Finset.disjoint_left.mp (τ.disjoint hS1 hS2 hSne) ha1 (haeq ▸ ha2)
                sup_parts := by
                  ext x
                  simp only [Finset.mem_sup, Finset.mem_insert, Finset.mem_image, id_eq,
                    Finset.mem_univ, iff_true]
                  by_cases hx : x ∈ C
                  · exact ⟨C, Or.inl rfl, hx⟩
                  · let a := eR ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩
                    have ha : a ∈ Finset.univ := Finset.mem_univ a
                    rw [← τ.sup_parts, Finset.mem_sup] at ha
                    rcases ha with ⟨S, hS, haS⟩
                    refine ⟨liftSet S, Or.inr ⟨S, hS, rfl⟩, ?_⟩
                    exact Finset.mem_image.mpr ⟨a, haS, by simp [a]⟩
                bot_notMem := by
                  simp only [Finset.mem_insert, Finset.mem_image, Finset.bot_eq_empty]
                  rintro (h1 | ⟨S, hS, h2⟩)
                  · exact Finset.nonempty_iff_ne_empty.mp ⟨v0, hv0C⟩ h1.symm
                  · obtain ⟨a, ha⟩ := τ.nonempty_of_mem_parts hS
                    have hmem : (eR.symm a).1 ∈ liftSet S := Finset.mem_image.mpr ⟨a, ha, rfl⟩
                    rw [h2] at hmem
                    exact Finset.notMem_empty _ hmem }
            have hσ0 : block0 σ = C := by
              have hCmem : C ∈ σ.parts := Finset.mem_insert_self C _
              exact σ.eq_of_mem_parts (hpart0 σ) hCmem (hmem0 σ) hv0C
            ⟨σ, hσ0⟩
          left_inv := fun ⟨σ, hσ⟩ => by
            have hCmem : C ∈ σ.parts := hσ ▸ hpart0 σ
            apply Subtype.ext; ext B
            simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and,
              Subtype.exists]
            constructor
            · rintro (rfl | ⟨S, ⟨D, hD, rfl⟩, rfl⟩)
              · exact hCmem
              · have hDsub : D ⊆ Finset.univ \ C := by
                  intro x hx
                  have hne : D ≠ C := (Finset.mem_erase.mp hD).1
                  have hDmem : D ∈ σ.parts := (Finset.mem_erase.mp hD).2
                  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
                    fun hxC => Finset.disjoint_left.mp (σ.disjoint hDmem hCmem hne) hx hxC⟩
                have hDeq : liftSet (dropSet D hDsub) = D := by
                  ext x
                  simp only [liftSet, dropSet, Finset.mem_image, Finset.mem_attach, true_and,
                    Subtype.exists]
                  constructor
                  · rintro ⟨a, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
                  · intro hx; exact ⟨eR ⟨x, hDsub hx⟩, ⟨x, hx, rfl⟩, by simp⟩
                rw [hDeq]
                exact (Finset.mem_erase.mp hD).2
            · intro hB
              by_cases hBC : B = C
              · exact Or.inl hBC
              · right
                have hBer : B ∈ σ.parts.erase C := Finset.mem_erase.mpr ⟨hBC, hB⟩
                have hBsub : B ⊆ Finset.univ \ C := by
                  intro x hx
                  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
                    fun hxC => Finset.disjoint_left.mp (σ.disjoint hB hCmem hBC) hx hxC⟩
                refine ⟨dropSet B hBsub, ⟨B, hBer, rfl⟩, ?_⟩
                ext x
                simp only [liftSet, dropSet, Finset.mem_image, Finset.mem_attach, true_and,
                  Subtype.exists]
                constructor
                · rintro ⟨a, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
                · intro hx; exact ⟨eR ⟨x, hBsub hx⟩, ⟨x, hx, rfl⟩, by simp⟩
          right_inv := fun τ => by
            ext S
            simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
              Finset.mem_erase, Finset.mem_insert]
            constructor
            · rintro ⟨B, ⟨hBne, rfl | ⟨T, hT, rfl⟩⟩, rfl⟩
              · exact absurd rfl hBne
              · have hTsub : liftSet T ⊆ Finset.univ \ C := by
                  intro x hx
                  rw [Finset.mem_image] at hx
                  rcases hx with ⟨a, _, rfl⟩
                  exact (eR.symm a).2
                have hTeq : dropSet (liftSet T) hTsub = T := by
                  ext a
                  simp only [dropSet, liftSet, Finset.mem_image, Finset.mem_attach, true_and,
                    Subtype.exists]
                  constructor
                  · rintro ⟨x, ⟨b, hb, rfl⟩, hba⟩
                    have heq : b = a := by simpa using hba
                    exact heq ▸ hb
                  · intro ha; exact ⟨(eR.symm a).1, ⟨a, ha, rfl⟩, by simp⟩
                rwa [hTeq]
            · intro hS
              have hne : liftSet S ≠ C := by
                intro heq
                obtain ⟨a, ha⟩ := τ.nonempty_of_mem_parts hS
                have hmem : (eR.symm a).1 ∈ C :=
                  (Finset.ext_iff.mp heq (eR.symm a).1).mp (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
                exact (Finset.mem_sdiff.mp (eR.symm a).2).2 hmem
              refine ⟨liftSet S, ⟨hne, Or.inr ⟨S, hS, rfl⟩⟩, ?_⟩
              ext a
              simp only [dropSet, liftSet, Finset.mem_image, Finset.mem_attach, true_and,
                Subtype.exists]
              constructor
              · rintro ⟨x, ⟨b, hb, rfl⟩, hba⟩
                have heq : b = a := by simpa using hba
                exact heq ▸ hb
              · intro ha; exact ⟨(eR.symm a).1, ⟨a, ha, rfl⟩, by simp⟩ }
      have hterm_eq : ∀ τ : Finpartition (Finset.univ : Finset (Fin (n - k))),
          X ^ (Φ.symm τ).1.parts.card * ∏ B ∈ (Φ.symm τ).1.parts, connGraphPoly B.card =
            X * connGraphPoly k * (X ^ τ.parts.card * ∏ S ∈ τ.parts, connGraphPoly S.card) := by
        intro τ
        have hCnotMem : C ∉ τ.parts.image liftSet := by
          rw [Finset.mem_image]
          rintro ⟨S, hS, heq⟩
          obtain ⟨a, ha⟩ := τ.nonempty_of_mem_parts hS
          have hmem : (eR.symm a).1 ∈ C :=
            (Finset.ext_iff.mp heq (eR.symm a).1).mp (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
          exact (Finset.mem_sdiff.mp (eR.symm a).2).2 hmem
        have hlift_inj : Function.Injective liftSet := by
          intro S1 S2 h
          ext a
          have h1 : (eR.symm a).1 ∈ liftSet S1 ↔ (eR.symm a).1 ∈ liftSet S2 := by rw [h]
          simp only [liftSet, Finset.mem_image] at h1
          constructor
          · intro ha
            obtain ⟨b, hb, hba⟩ := h1.mp ⟨a, ha, rfl⟩
            exact (eR.symm.injective (Subtype.ext hba)) ▸ hb
          · intro ha
            obtain ⟨b, hb, hba⟩ := h1.mpr ⟨a, ha, rfl⟩
            exact (eR.symm.injective (Subtype.ext hba)) ▸ hb
        change X ^ (insert C (τ.parts.image liftSet)).card *
            ∏ B ∈ insert C (τ.parts.image liftSet), connGraphPoly B.card = _
        rw [Finset.card_insert_of_notMem hCnotMem, Finset.card_image_of_injective _ hlift_inj,
          Finset.prod_insert hCnotMem, Finset.prod_image (fun _ _ _ _ h => hlift_inj h)]
        simp_rw [hlift_card, pow_succ']
        ring
      rw [Finset.sum_subtype (p := fun σ : Finpartition (Finset.univ : Finset (Fin n)) => block0 σ = C)
        (Finset.univ.filter fun σ : Finpartition (Finset.univ : Finset (Fin n)) => block0 σ = C)
        (fun _ => by simp)]
      rw [Fintype.sum_equiv Φ _
        (fun τ => X * connGraphPoly k * (X ^ τ.parts.card * ∏ S ∈ τ.parts, connGraphPoly S.card))
        (fun σ => by have := hterm_eq (Φ σ); rwa [Equiv.symm_apply_apply] at this)]
      rw [← Finset.mul_sum]
      rfl
    rw [Finset.sum_congr rfl hfib]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 n)]
    · apply Finset.sum_congr rfl
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      have hconst : ∀ C ∈ (Finset.univ.filter fun C : Finset (Fin n) => v0 ∈ C).filter
          (fun C => C.card = k),
          X * connGraphPoly C.card * zeroDiagAux (n - C.card) =
            X * connGraphPoly k * zeroDiagAux (n - k) := by
        intro C hC; rw [(Finset.mem_filter.mp hC).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hcount : ((Finset.univ.filter fun C : Finset (Fin n) => v0 ∈ C).filter
          (fun C => C.card = k)).card = Nat.choose (n - 1) (k - 1) := by
        have hbij : ((Finset.univ.filter fun C : Finset (Fin n) => v0 ∈ C).filter
            (fun C => C.card = k)).card =
            (Finset.powersetCard (k - 1) (Finset.univ.erase v0)).card := by
          refine Finset.card_bij (fun C _ => C.erase v0) ?_ ?_ ?_
          · intro C hC
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
            rw [Finset.mem_powersetCard]
            exact ⟨Finset.erase_subset_erase v0 (Finset.subset_univ C),
              by rw [Finset.card_erase_of_mem hC.1, hC.2]⟩
          · intro C1 hC1 C2 hC2 h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC1 hC2
            rw [← Finset.insert_erase hC1.1, ← Finset.insert_erase hC2.1, h]
          · intro S hS
            rw [Finset.mem_powersetCard] at hS
            have hv0S : v0 ∉ S := fun h => (Finset.notMem_erase v0 Finset.univ) (hS.1 h)
            refine ⟨insert v0 S, ?_, Finset.erase_insert hv0S⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert_self,
              Finset.card_insert_of_notMem hv0S, hS.2]
            omega
        rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ v0),
          Finset.card_univ, Fintype.card_fin]
      rw [hcount]
      unfold zeroDiagAux
      ring
    · intro C hC
      rw [Finset.mem_Icc]
      exact ⟨Finset.card_pos.mpr ⟨v0, (Finset.mem_filter.mp hC).2⟩,
        by simpa using Finset.card_le_univ C⟩
  · intro σ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem0 σ⟩

/-- The algebra of `connGraphPoly_four`, stated without `connGraphPoly`. When `simp` rewrites
the recurrence for `connGraphPoly` itself, the kernel is very slow to check the proof. -/
private lemma four_of_connGraph_recurrence {R : Type*} [CommRing R] (x : R) (c : ℕ → R)
    (h : x ^ Nat.choose 4 2 = ∑ k ∈ Finset.Icc 1 4,
      (Nat.choose (4 - 1) (k - 1) : R) * c k * x ^ Nat.choose (4 - k) 2)
    (h1 : c 1 = 1) (h2 : c 2 = x - 1) (h3 : c 3 = (x - 1) ^ 2 * (x + 2)) :
    c 4 = x ^ 6 - 4 * x ^ 3 - 3 * x ^ 2 + 12 * x - 6 := by
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)] at h
  have h42 : Nat.choose 4 2 = 6 := by decide
  have h32 : Nat.choose 3 2 = 3 := by decide
  have h31 : Nat.choose 3 1 = 3 := by decide
  have h22 : Nat.choose 2 2 = 1 := by decide
  simp [h1, h2, h3, h42, h32, h31, h22] at h
  linear_combination -h

lemma connGraphPoly_four :
    connGraphPoly 4 = X ^ 6 - 4 * X ^ 3 - 3 * X ^ 2 + 12 * X - 6 :=
  four_of_connGraph_recurrence X connGraphPoly (connGraphPoly_recurrence (by decide))
    connGraphPoly_one connGraphPoly_two connGraphPoly_three

lemma zeroDiagAux_one : zeroDiagAux 1 = X := by
  have h := zeroDiagAux_recurrence (n := 1) le_rfl
  simp [connGraphPoly_one, zeroDiagAux_zero] at h
  exact h

lemma zeroDiagAux_two : zeroDiagAux 2 = 2 * X ^ 2 - X := by
  have h := zeroDiagAux_recurrence (n := 2) (by decide)
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)] at h
  simp [connGraphPoly_one, connGraphPoly_two, zeroDiagAux_zero, zeroDiagAux_one] at h
  linear_combination h

lemma zeroDiagAux_three :
    zeroDiagAux 3 = X ^ 4 + 4 * X ^ 3 - 6 * X ^ 2 + 2 * X := by
  have h := zeroDiagAux_recurrence (n := 3) (by decide)
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h
  have h21 : Nat.choose 2 1 = 2 := by decide
  simp [connGraphPoly_one, connGraphPoly_two, connGraphPoly_three,
    zeroDiagAux_zero, zeroDiagAux_one, zeroDiagAux_two, h21] at h
  linear_combination h

/-- The algebra of `zeroDiagAux_four`, stated without `connGraphPoly` and `zeroDiagAux`, for the
same reason as `four_of_connGraph_recurrence`. -/
private lemma four_of_zeroDiag_recurrence {R : Type*} [CommRing R] (x : R) (c z : ℕ → R)
    (h : z 4 = ∑ k ∈ Finset.Icc 1 4,
      (Nat.choose (4 - 1) (k - 1) : R) * x * c k * z (4 - k))
    (h1 : c 1 = 1) (h2 : c 2 = x - 1) (h3 : c 3 = (x - 1) ^ 2 * (x + 2))
    (h4 : c 4 = x ^ 6 - 4 * x ^ 3 - 3 * x ^ 2 + 12 * x - 6)
    (z0 : z 0 = 1) (z1 : z 1 = x) (z2 : z 2 = 2 * x ^ 2 - x)
    (z3 : z 3 = x ^ 4 + 4 * x ^ 3 - 6 * x ^ 2 + 2 * x) :
    z 4 = x ^ 7 + 4 * x ^ 5 + 6 * x ^ 4 - 27 * x ^ 3 + 23 * x ^ 2 - 6 * x := by
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)] at h
  have h31 : Nat.choose 3 1 = 3 := by decide
  have h32 : Nat.choose 3 2 = 3 := by decide
  simp [h1, h2, h3, h4,
    z0, z1, z2, z3, h31, h32] at h
  linear_combination h

lemma zeroDiagAux_four :
    zeroDiagAux 4 = X ^ 7 + 4 * X ^ 5 + 6 * X ^ 4 - 27 * X ^ 3 + 23 * X ^ 2 - 6 * X :=
  four_of_zeroDiag_recurrence X connGraphPoly zeroDiagAux (zeroDiagAux_recurrence (by decide))
    connGraphPoly_one connGraphPoly_two connGraphPoly_three connGraphPoly_four
    zeroDiagAux_zero zeroDiagAux_one zeroDiagAux_two zeroDiagAux_three

/-- **(A1b) Explicit `Z_1`, `Z_2`, `Z_3`, `Z_4`.** -/
theorem zeroDiagPoly_one : zeroDiagPoly 1 = 1 := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℤ))
  rw [X_mul_zeroDiagPoly 1 le_rfl, zeroDiagAux_one]
  simp

theorem zeroDiagPoly_two : zeroDiagPoly 2 = 2 * Polynomial.X - 1 := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℤ))
  rw [X_mul_zeroDiagPoly 2 (by decide), zeroDiagAux_two]
  simp; ring

theorem zeroDiagPoly_three :
    zeroDiagPoly 3 =
      Polynomial.X ^ 4 + 4 * Polynomial.X ^ 3 - 6 * Polynomial.X ^ 2 + 2 * Polynomial.X := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℤ))
  rw [X_mul_zeroDiagPoly 3 (by decide), zeroDiagAux_three]
  simp

theorem zeroDiagPoly_four :
    zeroDiagPoly 4 =
      Polynomial.X ^ 9 + 4 * Polynomial.X ^ 7 + 6 * Polynomial.X ^ 6 -
        27 * Polynomial.X ^ 5 + 23 * Polynomial.X ^ 4 - 6 * Polynomial.X ^ 3 := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℤ))
  rw [X_mul_zeroDiagPoly 4 (by decide), zeroDiagAux_four]
  have h32 : Nat.choose 3 2 = 3 := by decide
  simp [h32]; ring

end NilpotentMatricesPrescribedDiagonalCount
