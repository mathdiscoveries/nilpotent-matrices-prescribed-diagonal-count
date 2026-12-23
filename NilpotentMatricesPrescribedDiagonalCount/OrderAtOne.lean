/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NilpotentMatricesPrescribedDiagonalCount.PolyInvariants
public import NilpotentMatricesPrescribedDiagonalCount.Consequences
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# The order of the counting polynomial at `X = 1`

Kreweras's recurrence at `X = 1`, together with Abel's binomial identity, gives Cayley's formula
`J_m(1) = m^(m-2)`. For `n ≥ 1` and trace-zero `d`, the identity `c_m = (X-1)^(m-1) J_m` for `m ≥ 1`
and the partition sum for `P_d` then give the exact order of vanishing of `P_d` at `X = 1` and the
leading coefficient there.
-/

@[expose] public section

set_option autoImplicit false

namespace NilpotentMatricesPrescribedDiagonalCount

open Polynomial

/-- The alternating sum `∑ (-1)^(n-i) C(n,i) (1+i)^(n-1)` vanishes for `n ≥ 1`. -/
lemma alternating_sum_choose_pow {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range (n + 1), ((-1 : ℚ) ^ (n - i) * (n.choose i : ℚ)) * (1 + (i : ℚ)) ^ (n - 1)
      = 0 := by
  have h := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℚ) (j := n - 1) (n := n) (by omega)) 1
  rw [fwdDiff_iter_eq_sum_shift] at h
  simpa [zsmul_eq_mul] using h

/-- Abel's binomial identity, as an identity of polynomials in `Y`. -/
lemma abel_identity_poly (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), C ((n.choose i : ℚ) * (1 + (i : ℚ)) ^ (i - 1)) *
      (X + C ((n : ℚ) - i)) ^ (n - i) = (X + C ((n : ℚ) + 1)) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    set P : ℚ[X] := ∑ i ∈ Finset.range (n + 1 + 1),
      C (((n + 1).choose i : ℚ) * (1 + (i : ℚ)) ^ (i - 1)) *
      (X + C (((n + 1 : ℕ) : ℚ) - i)) ^ (n + 1 - i) with hP
    set Q : ℚ[X] := (X + C (((n + 1 : ℕ) : ℚ) + 1)) ^ (n + 1) with hQ
    have hdP : derivative P = C ((n : ℚ) + 1) * (X + C ((n : ℚ) + 2)) ^ n := by
      have h1 : C ((n : ℚ) + 1) * (∑ i ∈ Finset.range (n + 1),
          C ((n.choose i : ℚ) * (1 + (i : ℚ)) ^ (i - 1)) *
          (X + C ((n : ℚ) - i)) ^ (n - i)).comp (X + 1) =
          C ((n : ℚ) + 1) * ((X + C ((n : ℚ) + 1)) ^ n).comp (X + 1) := by rw [ih]
      rw [← coe_compRingHom_apply, map_sum] at h1
      simp only [coe_compRingHom_apply, mul_comp, pow_comp, add_comp, X_comp, C_comp] at h1
      have h2 : (X + 1 + C ((n : ℚ) + 1) : ℚ[X]) = X + C ((n : ℚ) + 2) := by
        rw [add_assoc, ← C_1, ← C_add]; congr 2; ring
      rw [h2] at h1
      rw [← h1, hP, derivative_sum, Finset.sum_range_succ, Finset.mul_sum]
      have h3 : derivative (C (((n + 1).choose (n + 1) : ℚ) *
          (1 + ((n + 1 : ℕ) : ℚ)) ^ (n + 1 - 1)) *
          (X + C (((n + 1 : ℕ) : ℚ) - ((n + 1 : ℕ) : ℚ))) ^ (n + 1 - (n + 1))) = 0 := by
        rw [Nat.sub_self, pow_zero, mul_one, derivative_C]
      rw [h3, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h4 : n + 1 - i = (n - i) + 1 := by omega
      have h5 : ((n + 1).choose i : ℚ) * ((n - i : ℕ) + 1 : ℚ) = (n + 1) * (n.choose i : ℚ) := by
        have h7 : (n + 1).choose i * (n + 1 - i) = (n + 1) * n.choose i := by
          have := Nat.choose_mul_succ_eq n i
          linarith
        rw [h4] at h7
        exact_mod_cast h7
      rw [derivative_C_mul, h4, derivative_X_add_C_pow, Nat.add_sub_cancel, C_mul, C_mul]
      have h8 : (X + 1 + C ((n : ℚ) - i) : ℚ[X]) = X + C (((n + 1 : ℕ) : ℚ) - i) := by
        rw [add_assoc, ← C_1, ← C_add]; congr 2; push_cast; ring
      rw [h8]
      have h9 := congrArg (C : ℚ → ℚ[X]) h5
      rw [C_mul, C_mul] at h9
      push_cast at h9 ⊢
      linear_combination (C ((1 + (i : ℚ)) ^ (i - 1)) *
        (X + C ((n : ℚ) + 1 - i)) ^ (n - i)) * h9
    have hdQ : derivative Q = C ((n : ℚ) + 1) * (X + C ((n : ℚ) + 2)) ^ n := by
      rw [hQ, derivative_X_add_C_pow, Nat.add_sub_cancel]
      push_cast
      congr 3
      congr 1
      ring
    have hconst : derivative (P - Q) = 0 := by rw [derivative_sub, hdP, hdQ, sub_self]
    have hdeg := derivative_eq_zero.mp hconst
    rw [natDegree_eq_zero] at hdeg
    obtain ⟨c, hc⟩ := hdeg
    have hev : (P - Q).eval (-((n : ℚ) + 2)) = 0 := by
      rw [eval_sub, hP, hQ, eval_finsetSum]
      have h1 : ((X + C (((n + 1 : ℕ) : ℚ) + 1)) ^ (n + 1) : ℚ[X]).eval (-((n : ℚ) + 2)) = 0 := by
        rw [eval_pow, eval_add, eval_X, eval_C]
        have : (-((n : ℚ) + 2) + (((n + 1 : ℕ) : ℚ) + 1)) = 0 := by push_cast; ring
        rw [this, zero_pow (Nat.succ_ne_zero n)]
      rw [h1, sub_zero, ← alternating_sum_choose_pow (n := n + 1) (by omega)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_C]
      have h2 : (-((n : ℚ) + 2) + (((n + 1 : ℕ) : ℚ) - i)) = (-1) * (1 + (i : ℚ)) := by
        push_cast; ring
      rw [h2, mul_pow]
      have h3 : (1 + (i : ℚ)) ^ (i - 1) * (1 + (i : ℚ)) ^ (n + 1 - i) =
          (1 + (i : ℚ)) ^ (n + 1 - 1) := by
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · simp
        · rw [← pow_add]; congr 1; omega
      linear_combination (((n + 1).choose i : ℚ) * (-1) ^ (n + 1 - i)) * h3
    rw [← hc, eval_C] at hev
    rw [hev, C_0] at hc
    exact sub_eq_zero.mp hc.symm

/-- The case `x = y = 1` of Abel's identity. -/
lemma abel_identity_one (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℤ) * (i + 1 : ℤ) ^ i *
      ((n - i : ℕ) + 1 : ℤ) ^ (n - i - 1) = (n + 2 : ℤ) ^ n := by
  have h := congrArg (Polynomial.eval 1) (abel_identity_poly n)
  rw [eval_finsetSum] at h
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X] at h
  rw [← Finset.sum_range_reflect] at h
  have h' : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℚ) * (i + 1 : ℚ) ^ i *
      ((n - i : ℕ) + 1 : ℚ) ^ (n - i - 1) = (n + 2 : ℚ) ^ n := by
    rw [show ((n : ℚ) + 2) = 1 + (n + 1) by ring, ← h]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : n + 1 - 1 - i = n - i := by omega
    have h2 : n - (n - i) = i := by omega
    rw [h1, h2, Nat.choose_symm hi', Nat.cast_sub hi']
    have h3 : (1 + ((n : ℚ) - (n - i))) = i + 1 := by ring
    rw [h3]
    ring
  exact_mod_cast h'

/-- **Cayley's formula:** `J_m(1) = m^(m-2)`, the number of trees on `m ≥ 1` labelled vertices. -/
theorem treeInversionPoly_eval_one {m : ℕ} (hm : 1 ≤ m) :
    (treeInversionPoly m).eval 1 = (m : ℤ) ^ (m - 2) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 2 with h | h
    · have : m = 1 := by omega
      subst this
      rw [treeInversionPoly_values.1]
      simp
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
      rw [treeInversionPoly_kreweras h, eval_finsetSum]
      have h1 : n + 2 - 2 = n := by omega
      have h2 : ((n + 2 : ℕ) : ℤ) ^ n = (n + 2 : ℤ) ^ n := by push_cast; rfl
      rw [h1, h2, ← abel_identity_one n]
      have h3 : Finset.Icc 1 (n + 2 - 1) = (Finset.range (n + 1)).map (addRightEmbedding 1) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, addRightEmbedding_apply]
        exact ⟨fun hx => ⟨x - 1, by omega, by omega⟩, by rintro ⟨a, ha, rfl⟩; omega⟩
      rw [h3, Finset.sum_map]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [addRightEmbedding_apply, eval_mul, eval_mul, eval_mul, ih (i + 1) (by omega) (by omega),
        ih (n + 2 - (i + 1)) (by omega) (by omega)]
      have h4 : n + 2 - (i + 1) = (n - i) + 1 := by omega
      have h5 : n - i + 1 - 2 = n - i - 1 := by omega
      rw [h4, h5, Nat.add_sub_cancel]
      have h6 : (∑ j ∈ Finset.range (i + 1), (X : ℤ[X]) ^ j).eval 1 = (i + 1 : ℤ) := by
        simp [eval_finsetSum]
      have h7 : (i + 1 : ℤ) * ((i + 1 : ℕ) : ℤ) ^ (i + 1 - 2) = (i + 1 : ℤ) ^ i := by
        push_cast
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · simp
        · rw [← pow_succ']; congr 1; omega
      rw [h6, eval_natCast, mul_assoc (n.choose i : ℤ), h7]
      push_cast
      ring

/-- **(A1d) Order at `X = 1`.** -/
theorem prescribedDiagPoly_order_at_one {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (d : Fin n → K) (hd : (∑ i : Fin n, d i) = 0) :
    open Classical in
    ∃ R : Polynomial ℤ,
      prescribedDiagPoly d = (Polynomial.X - 1) ^ (n - maxZeroSumParts d) * R ∧
      R.eval 1 =
        ∑ σ : Finpartition (Finset.univ : Finset (Fin n)) with
          IsZeroSumPartition d σ ∧ σ.parts.card = maxZeroSumParts d,
          ∏ C ∈ σ.parts, (C.card : ℤ) ^ (C.card - 2) ∧
      0 < R.eval 1 := by
  classical
  set r := maxZeroSumParts d with hr
  have hle : ∀ σ : Finpartition (Finset.univ : Finset (Fin n)), IsZeroSumPartition d σ →
      σ.parts.card ≤ r := by
    intro σ hσ
    rw [hr, maxZeroSumParts]
    convert Finset.le_sup (f := fun σ : Finpartition (Finset.univ : Finset (Fin n)) =>
      σ.parts.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ⟩)
  have hrn : ∀ σ : Finpartition (Finset.univ : Finset (Fin n)), σ.parts.card ≤ n := by
    intro σ
    simpa using σ.card_parts_le_card
  have hne : (Finset.univ.filter fun σ : Finpartition (Finset.univ : Finset (Fin n)) =>
      IsZeroSumPartition d σ).Nonempty := by
    have hu : (Finset.univ : Finset (Fin n)) ≠ ⊥ := by
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      exact Finset.univ_nonempty.ne_empty
    refine ⟨Finpartition.indiscrete hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro C hC
    have : C = Finset.univ := by simpa using hC
    rw [this, hd]
  obtain ⟨σ₀, hσ₀, hmax⟩ := Finset.exists_mem_eq_sup _ hne
    (fun σ : Finpartition (Finset.univ : Finset (Fin n)) => σ.parts.card)
  have hmax' : σ₀.parts.card = r := by
    rw [hr, maxZeroSumParts, ← hmax]
  have hσ₀' := (Finset.mem_filter.mp hσ₀).2
  have hcard : ∀ (σ : Finpartition (Finset.univ : Finset (Fin n))), ∀ C ∈ σ.parts, 1 ≤ C.card :=
    fun σ C hC => Finset.card_pos.mpr (σ.nonempty_of_mem_parts hC)
  have hev : ((X : ℤ[X]) ^ Nat.choose (n - 1) 2 *
      ∑ σ : Finpartition (Finset.univ : Finset (Fin n)) with IsZeroSumPartition d σ,
        X ^ (σ.parts.card - 1) * ((X - 1) ^ (r - σ.parts.card) *
          ∏ C ∈ σ.parts, treeInversionPoly C.card)).eval 1 =
      ∑ σ : Finpartition (Finset.univ : Finset (Fin n)) with
          IsZeroSumPartition d σ ∧ σ.parts.card = r,
          ∏ C ∈ σ.parts, (C.card : ℤ) ^ (C.card - 2) := by
    rw [eval_mul, eval_pow, eval_X, one_pow, one_mul, eval_finsetSum, ← Finset.filter_filter,
      Finset.sum_filter (fun σ : Finpartition (Finset.univ : Finset (Fin n)) => σ.parts.card = r)]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have h1 := hle σ (Finset.mem_filter.mp hσ).2
    rw [eval_mul, eval_mul, eval_pow, eval_X, one_pow, one_mul, eval_pow, eval_sub, eval_X,
      eval_one, sub_self, eval_prod]
    split_ifs with h
    · rw [h, Nat.sub_self, pow_zero, one_mul]
      exact Finset.prod_congr rfl fun C hC => treeInversionPoly_eval_one (hcard σ C hC)
    · rw [zero_pow (by omega), zero_mul]
  refine ⟨_, ?_, hev, ?_⟩
  · rw [prescribedDiagPoly, mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have h1 := hle σ (Finset.mem_filter.mp hσ).2
    have h2 := hrn σ₀
    have h3 : ∏ C ∈ σ.parts, connGraphPoly C.card =
        (X - 1) ^ (n - σ.parts.card) * ∏ C ∈ σ.parts, treeInversionPoly C.card := by
      rw [Finset.prod_congr rfl fun C hC => connGraphPoly_eq_treeInversionPoly (hcard σ C hC),
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      congr 2
      have h4 : ∑ C ∈ σ.parts, C.card = n := by simpa using σ.sum_card_parts
      rw [Finset.sum_tsub_distrib _ (hcard σ), h4]
      simp
    have h5 : n - σ.parts.card = (n - r) + (r - σ.parts.card) := by omega
    rw [h3, h5, pow_add]
    ring
  · rw [hev]
    refine Finset.sum_pos (fun σ _ => Finset.prod_pos fun C hC => ?_)
      ⟨σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ₀', hmax'⟩⟩
    have := hcard σ C hC
    positivity

end NilpotentMatricesPrescribedDiagonalCount
