/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Smooth.Locus

/-!
# Nilpotent matrices over `F_q` with a prescribed diagonal: statements

For `n ≥ 1`, the number `N(d)` of nilpotent `n × n` matrices over a finite field with diagonal `d`
is a sum over the set partitions of the index set all of whose blocks have zero `d`-sum. This file
states that formula, its consequences for the counting polynomial, and the geometry of the scheme
`𝒩_d` of nilpotent matrices with diagonal `d`, for `d` of trace zero. It imports only Mathlib, and
every proof here is a placeholder.
-/

@[expose] public section

set_option autoImplicit false

namespace NilpotentMatricesPrescribedDiagonalCount

/-- Number of nilpotent `n × n` matrices (`A ^ n = 0`) over a finite field `K`. -/
noncomputable def nilpotentCount (K : Type*) [Field K] [Fintype K] (n : ℕ) : ℕ :=
  open Classical in
  Fintype.card {A : Matrix (Fin n) (Fin n) K // A ^ n = 0}

/-- Number of nilpotent `n × n` matrices over `K` with prescribed diagonal `d`. -/
noncomputable def prescribedDiagNilpotentCount (K : Type*) [Field K] [Fintype K]
    {n : ℕ} (d : Fin n → K) : ℕ :=
  open Classical in
  Fintype.card {A : Matrix (Fin n) (Fin n) K // A ^ n = 0 ∧ Matrix.diag A = d}

/-- Number of nilpotent `n × n` matrices over `K` with zero diagonal. -/
noncomputable def zeroDiagNilpotentCount (K : Type*) [Field K] [Fintype K] (n : ℕ) : ℕ :=
  prescribedDiagNilpotentCount K (fun _ : Fin n => (0 : K))

/-- Number of ordered pairs `(i, j)` with `i < j` and `t i ≠ t j`. -/
noncomputable def distinctPairs {K : Type*} [Field K] {n : ℕ} (t : Fin n → K) : ℕ :=
  open Classical in
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ t p.1 ≠ t p.2).card

/-- Connected labelled simple graph generating polynomial `c_m(X) = ∑_{G conn} (X - 1)^|E(G)|`. -/
noncomputable def connGraphPoly (m : ℕ) : Polynomial ℤ :=
  open Classical in
  ∑ G : SimpleGraph (Fin m) with G.Connected, (Polynomial.X - 1) ^ G.edgeFinset.card

/-- `(v, u)` is an inversion of a tree `T` on `Fin m` rooted at `0` iff `v ≠ 0`, `u < v`,
and `v` lies on the unique simple path in `T` from `0` to `u`. -/
def IsTreeInversion {m : ℕ} (hm : 0 < m) (T : SimpleGraph (Fin m)) (v u : Fin m) : Prop :=
  v.1 ≠ 0 ∧ u < v ∧ ∃ p : T.Walk ⟨0, hm⟩ u, p.IsPath ∧ v ∈ p.support

/-- Number of inversions of a tree `T` on `Fin m` rooted at `0`. -/
noncomputable def treeInvCount {m : ℕ} (hm : 0 < m) (T : SimpleGraph (Fin m)) : ℕ :=
  open Classical in
  Fintype.card {p : Fin m × Fin m // IsTreeInversion hm T p.1 p.2}

/-- Tree inversion enumerator `J_m(X) = ∑_{T tree on Fin m} X^{inv(T)}` (with `J_0 = 0`). -/
noncomputable def treeInversionPoly : ℕ → Polynomial ℤ
  | 0 => 0
  | m + 1 =>
    open Classical in
    ∑ T : SimpleGraph (Fin (m + 1)) with T.IsTree,
      Polynomial.X ^ treeInvCount (Nat.succ_pos m) T

/-- A set partition `σ` of `Fin n` is `d`-zero-sum iff every block `C ∈ σ.parts` has `∑ i ∈ C, d i = 0`. -/
def IsZeroSumPartition {K : Type*} [AddCommMonoid K] {n : ℕ}
    (d : Fin n → K) (σ : Finpartition (Finset.univ : Finset (Fin n))) : Prop :=
  ∀ C ∈ σ.parts, ∑ i ∈ C, d i = 0

/-- The counting polynomial `P_d(X) ∈ ℤ[X]` associated with diagonal `d : Fin n → K`:
`X^(C(n-1, 2)) * ∑_{σ ∈ Π_n(d)} X^(|σ| - 1) * ∏_{C ∈ σ} c_{|C|}(X)`. -/
noncomputable def prescribedDiagPoly {K : Type*} [AddCommMonoid K] {n : ℕ}
    (d : Fin n → K) : Polynomial ℤ :=
  open Classical in
  Polynomial.X ^ Nat.choose (n - 1) 2 *
    ∑ σ : Finpartition (Finset.univ : Finset (Fin n)) with IsZeroSumPartition d σ,
      Polynomial.X ^ (σ.parts.card - 1) * ∏ C ∈ σ.parts, connGraphPoly C.card

/-- The zero-diagonal counting polynomial `Z_n(X) ∈ ℤ[X]`, independent of the base field. -/
noncomputable def zeroDiagPoly (n : ℕ) : Polynomial ℤ :=
  Polynomial.X ^ Nat.choose (n - 1) 2 *
    ∑ σ : Finpartition (Finset.univ : Finset (Fin n)),
      Polynomial.X ^ (σ.parts.card - 1) * ∏ C ∈ σ.parts, connGraphPoly C.card

/-- Spanning-subgraph form (F2) of the prescribed-diagonal nilpotent count over `K`. -/
noncomputable def spanningSubgraphCount (K : Type*) [Field K] [Fintype K]
    {n : ℕ} (d : Fin n → K) : ℤ :=
  open Classical in
  ∑ G : SimpleGraph (Fin n),
    if ∀ c : G.ConnectedComponent, (∑ i with G.connectedComponentMk i = c, d i) = 0 then
      ((Fintype.card K : ℤ) ^ (Nat.choose (n - 1) 2 + (Fintype.card G.ConnectedComponent - 1))) *
        ((Fintype.card K : ℤ) - 1) ^ G.edgeFinset.card
    else 0

/-- A diagonal `d : Fin n → K` is generic (subset-sum-free) iff its total sum is `0` and
no proper nonempty subset `S ⊂ Fin n` sums to `0`. -/
def IsGenericDiag {K : Type*} [AddCommMonoid K] {n : ℕ} (d : Fin n → K) : Prop :=
  (∑ i : Fin n, d i) = 0 ∧
    ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, d i ≠ 0

/-- The largest number of blocks of a `d`-zero-sum set partition (`0` if there is none). -/
noncomputable def maxZeroSumParts {K : Type*} [AddCommMonoid K] {n : ℕ} (d : Fin n → K) : ℕ :=
  open Classical in
  (Finset.univ.filter fun σ : Finpartition (Finset.univ : Finset (Fin n)) =>
    IsZeroSumPartition d σ).sup fun σ => σ.parts.card

/-- `B` is the conjugate `diag(t) * A * diag(t)⁻¹` of `A` for some invertible diagonal `t`. -/
def TorusConj {K : Type*} [Field K] {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ t : Fin n → Kˣ,
    B = Matrix.diagonal (fun i => (t i : K)) * A * Matrix.diagonal (fun i => ((t i)⁻¹ : K))

/-- The off-diagonal positions of an `n × n` matrix. -/
abbrev OffDiag (n : ℕ) : Type := {p : Fin n × Fin n // p.1 ≠ p.2}

/-- The matrix with diagonal `d` and an independent variable `x_{ij}` at each position `i ≠ j`. -/
noncomputable def genericMatrix {F : Type*} [Field F] {n : ℕ} (d : Fin n → F) :
    Matrix (Fin n) (Fin n) (MvPolynomial (OffDiag n) F) :=
  Matrix.of fun i j =>
    if h : i ≠ j then MvPolynomial.X ⟨(i, j), h⟩ else MvPolynomial.C (d i)

/-- The ideal `(e_2, …, e_n)` of `F[x_{ij}]_{i ≠ j}`. Its `n - 1` generators are the coefficients
of `t^0, …, t^(n-2)` in the characteristic polynomial of the generic matrix with diagonal `d`;
the coefficient of `t^(n-k)` is `(-1)^k e_k`. -/
noncomputable def nilpotentIdeal {F : Type*} [Field F] {n : ℕ} (d : Fin n → F) :
    Ideal (MvPolynomial (OffDiag n) F) :=
  Ideal.span (Set.range fun k : Fin (n - 1) => (genericMatrix d).charpoly.coeff k)

/-- The coordinate ring `F[x_{ij}]_{i ≠ j} / (e_2, …, e_n)` of the scheme `𝒩_d`, for `d` of trace
zero. For other `d` the zeros of the ideal are not nilpotent. -/
abbrev NilpotentCoordRing {F : Type*} [Field F] {n : ℕ} (d : Fin n → F) : Type _ :=
  MvPolynomial (OffDiag n) F ⧸ nilpotentIdeal d

/-- The tautological matrix of `𝒩_d`, with entries in the coordinate ring. -/
noncomputable def universalMatrix {F : Type*} [Field F] {n : ℕ} (d : Fin n → F) :
    Matrix (Fin n) (Fin n) (NilpotentCoordRing d) :=
  (genericMatrix d).map (Ideal.Quotient.mk (nilpotentIdeal d))

/-! ### Lemmas, the counting formula and its consequences -/

/-- **(L1) Fine–Herstein count:** `|N_m(F_q)| = q^(m^2 - m)` for all `m ≥ 0`. -/
theorem fine_herstein_count (K : Type*) [Field K] [Fintype K] (m : ℕ) :
    nilpotentCount K m = (Fintype.card K) ^ (m * m - m) := by
  sorry

/-- **(L2) Parabolic Fourier transform:** for any nontrivial `ψ : AddChar K ℂ` and diagonal `t`,
`∑_{A^n = 0} ψ(tr(diag(t) * A)) = q^(n^2 - n - e(t))`. -/
theorem parabolic_fourier_nilpotent (K : Type*) [Field K] [Fintype K]
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) {n : ℕ} (t : Fin n → K) :
    open Classical in
    (∑ A : Matrix (Fin n) (Fin n) K with A ^ n = 0,
      ψ (Matrix.trace (Matrix.diagonal t * A))) =
      ((Fintype.card K : ℂ) ^ (n * n - n - distinctPairs t)) := by
  sorry

/-- **(M1, boundary) Zero count on nonzero trace:** if `∑ d_i ≠ 0`, `N(d) = 0`. -/
theorem prescribed_diag_zero_of_trace_ne_zero (K : Type*) [Field K] [Fintype K]
    {n : ℕ} (d : Fin n → K) (hd : (∑ i : Fin n, d i) ≠ 0) :
    prescribedDiagNilpotentCount K d = 0 := by
  sorry

/-- **(M1, form F2) Spanning-subgraph formula:** for all `n ≥ 1` and `d : Fin n → K`. -/
theorem prescribed_diag_spanning_subgraph_formula (K : Type*) [Field K] [Fintype K]
    {n : ℕ} (hn : 1 ≤ n) (d : Fin n → K) :
    (prescribedDiagNilpotentCount K d : ℤ) = spanningSubgraphCount K d := by
  sorry

/-- **(M1, form F1) Zero-sum set-partition formula:** for all `n ≥ 1` and `d : Fin n → K`,
`N(d) = P_d(q)`. -/
theorem prescribed_diag_set_partition_formula (K : Type*) [Field K] [Fintype K]
    {n : ℕ} (hn : 1 ≤ n) (d : Fin n → K) :
    (prescribedDiagNilpotentCount K d : ℤ) = (prescribedDiagPoly d).eval (Fintype.card K : ℤ) := by
  sorry

/-- **(A1, extension invariance) Field-extension polynomiality:** for any ring hom `ι : K →+* L`
into a finite field `L`, `N_L(ι ∘ d) = P_d(|L|)`. -/
theorem prescribed_diag_extension_poly {K L : Type*} [Field K] [Field L] [Fintype L]
    (ι : K →+* L) {n : ℕ} (hn : 1 ≤ n) (d : Fin n → K) :
    (prescribedDiagNilpotentCount L (fun i => ι (d i)) : ℤ) =
      (prescribedDiagPoly d).eval (Fintype.card L : ℤ) := by
  sorry

/-- **(L3a) Connected-component recurrence,** for `m ≥ 1`:
`X^(C(m, 2)) = ∑_{k=1}^m C(m-1, k-1) c_k(X) X^(C(m-k, 2))`. -/
theorem connGraphPoly_recurrence {m : ℕ} (hm : 1 ≤ m) :
    Polynomial.X ^ Nat.choose m 2 =
      ∑ k ∈ Finset.Icc 1 m,
        (Nat.choose (m - 1) (k - 1) : Polynomial ℤ) *
          connGraphPoly k * Polynomial.X ^ Nat.choose (m - k) 2 := by
  sorry

/-- **(L3b) Tree-inversion identity:** `c_m(X) = (X - 1)^(m-1) * J_m(X)` for all `m ≥ 1`. -/
theorem connGraphPoly_eq_treeInversionPoly {m : ℕ} (hm : 1 ≤ m) :
    connGraphPoly m = (Polynomial.X - 1) ^ (m - 1) * treeInversionPoly m := by
  sorry

/-- **(L3c) Explicit `c_1`, `c_2`, `c_3`.** -/
theorem connGraphPoly_one : connGraphPoly 1 = 1 := by
  sorry

theorem connGraphPoly_two : connGraphPoly 2 = Polynomial.X - 1 := by
  sorry

theorem connGraphPoly_three :
    connGraphPoly 3 = (Polynomial.X - 1) ^ 2 * (Polynomial.X + 2) := by
  sorry

/-- **(A1a) Zero-diagonal Potts function-sum identity,** for `n ≥ 1`:
`q^n * Z_n(q) = q^(C(n, 2)) * ∑_{f : Fin n → K} q^(∑_{c : K} C(|f⁻¹(c)|, 2))`. -/
theorem zeroDiag_potts_formula (K : Type*) [Field K] [Fintype K] {n : ℕ} (hn : 1 ≤ n) :
    open Classical in
    (Fintype.card K : ℤ) ^ n * (zeroDiagNilpotentCount K n : ℤ) =
      (Fintype.card K : ℤ) ^ Nat.choose n 2 *
        ∑ f : Fin n → K,
          (Fintype.card K : ℤ) ^
            (∑ c : K, Nat.choose (Finset.univ.filter fun i : Fin n => f i = c).card 2) := by
  sorry

/-- **(A1b) Zero-diagonal polynomial equality for `n ≥ 1`, and explicit `Z_1, Z_2, Z_3, Z_4`.** -/
theorem zeroDiagNilpotentCount_eq_eval (K : Type*) [Field K] [Fintype K]
    {n : ℕ} (hn : 1 ≤ n) :
    (zeroDiagNilpotentCount K n : ℤ) = (zeroDiagPoly n).eval (Fintype.card K : ℤ) := by
  sorry

theorem zeroDiagPoly_one : zeroDiagPoly 1 = 1 := by
  sorry

theorem zeroDiagPoly_two : zeroDiagPoly 2 = 2 * Polynomial.X - 1 := by
  sorry

theorem zeroDiagPoly_three :
    zeroDiagPoly 3 =
      Polynomial.X ^ 4 + 4 * Polynomial.X ^ 3 - 6 * Polynomial.X ^ 2 + 2 * Polynomial.X := by
  sorry

theorem zeroDiagPoly_four :
    zeroDiagPoly 4 =
      Polynomial.X ^ 9 + 4 * Polynomial.X ^ 7 + 6 * Polynomial.X ^ 6 -
        27 * Polynomial.X ^ 5 + 23 * Polynomial.X ^ 4 - 6 * Polynomial.X ^ 3 := by
  sorry

/-- **(A1c) Degree `(n - 1)^2` and monicity for every trace-zero diagonal `d` when `n ≥ 3`.** -/
theorem prescribedDiagPoly_degree_and_monic {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n)
    (d : Fin n → K) (hd : (∑ i : Fin n, d i) = 0) :
    (prescribedDiagPoly d).degree = (((n - 1) ^ 2 : ℕ) : WithBot ℕ) ∧
      (prescribedDiagPoly d).Monic := by
  sorry

theorem zeroDiagPoly_degree_and_monic {n : ℕ} (hn : 3 ≤ n) :
    (zeroDiagPoly n).degree = (((n - 1) ^ 2 : ℕ) : WithBot ℕ) ∧
      (zeroDiagPoly n).Monic := by
  sorry

/-- **(A1d) Exact low-degree valuation `C(n-1, 2)` and lowest coefficient `(-1)^(n-1) (n-1)!`** for
`n ≥ 1` and every trace-zero `d`. -/
theorem prescribedDiagPoly_lowest_coeff {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (d : Fin n → K) (hd : (∑ i : Fin n, d i) = 0) :
    (∀ k < Nat.choose (n - 1) 2, (prescribedDiagPoly d).coeff k = 0) ∧
      (prescribedDiagPoly d).coeff (Nat.choose (n - 1) 2) =
        (-1 : ℤ) ^ (n - 1) * (Nat.factorial (n - 1) : ℤ) := by
  sorry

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
  sorry

/-- **(A1d) Evaluation at `X = 1`,** for `n ≥ 1` and trace-zero `d`: `P_d(1) = 1` iff `d = 0`,
else `0`. -/
theorem prescribedDiagPoly_eval_one {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (d : Fin n → K) (hd : (∑ i : Fin n, d i) = 0) :
    open Classical in
    (prescribedDiagPoly d).eval 1 = if d = 0 then 1 else 0 := by
  sorry

/-- **(B1) Generic-diagonal formula,** for `n ≥ 1` and generic `d`:
`N(d) = q^(C(n-1, 2)) * (q - 1)^(n - 1) * J_n(q)`. -/
theorem generic_diag_formula (K : Type*) [Field K] [Fintype K]
    {n : ℕ} (hn : 1 ≤ n) (d : Fin n → K) (hg : IsGenericDiag d) :
    (prescribedDiagNilpotentCount K d : ℤ) =
      (Fintype.card K : ℤ) ^ Nat.choose (n - 1) 2 *
        ((Fintype.card K : ℤ) - 1) ^ (n - 1) *
        (treeInversionPoly n).eval (Fintype.card K : ℤ) := by
  sorry

/-- **(C1a) Zero-sum subset invariance:** for `n ≥ 1`, `P_d` depends on `d` solely through its
family of zero-sum subsets, and hence `N(d)` is identical whenever two diagonals over finite fields
of equal cardinality share the same zero-sum subsets. -/
theorem prescribed_diag_subset_invariance {K₁ K₂ : Type*} [Field K₁] [Fintype K₁]
    [Field K₂] [Fintype K₂] {n : ℕ} (hn : 1 ≤ n)
    (d₁ : Fin n → K₁) (d₂ : Fin n → K₂)
    (hcard : Fintype.card K₁ = Fintype.card K₂)
    (hzero : ∀ S : Finset (Fin n), (∑ i ∈ S, d₁ i = 0) ↔ (∑ i ∈ S, d₂ i = 0)) :
    prescribedDiagNilpotentCount K₁ d₁ = prescribedDiagNilpotentCount K₂ d₂ := by
  sorry

/-- **(C1b) Extremality of `d = 0`:** for `n ≥ 2` and any `d`, `N(d) ≤ Z_n(q)`,
with equality iff `d = 0`. -/
theorem prescribed_diag_le_zeroDiag (K : Type*) [Field K] [Fintype K]
    {n : ℕ} (hn : 2 ≤ n) (d : Fin n → K) :
    prescribedDiagNilpotentCount K d ≤ zeroDiagNilpotentCount K n ∧
      (prescribedDiagNilpotentCount K d = zeroDiagNilpotentCount K n ↔ d = 0) := by
  sorry

/-- **(C1c) Total sum over all diagonals recovers Fine–Herstein:** `∑_d N(d) = q^(n^2 - n)`. -/
theorem prescribed_diag_sum_total (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    ∑ d : Fin n → K, prescribedDiagNilpotentCount K d = (Fintype.card K) ^ (n * n - n) := by
  sorry

/-- **(A2, existence)** For `n ≥ 1` over any field `K`, there exists a regular nilpotent matrix
with any prescribed trace-zero diagonal. The library proof uses the zero matrix as the witness
for `n = 1` and an upper Hessenberg matrix for `n ≥ 2`. -/
theorem exists_regular_nilpotent_prescribed_diag {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (d : Fin n → K) (hd : (∑ i : Fin n, d i) = 0) :
    ∃ A : Matrix (Fin n) (Fin n) K,
      A ^ n = 0 ∧ A ^ (n - 1) ≠ 0 ∧ Matrix.diag A = d := by
  sorry

/-- **(A2, `n = 2` sharpness) Exact equation of `2 × 2` nilpotent matrices with trace-zero diagonal.** -/
theorem nilpotent_2x2_iff {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K)
    (htr : A 0 0 + A 1 1 = 0) :
    A ^ 2 = 0 ↔ A 0 1 * A 1 0 = -(A 0 0) ^ 2 := by
  sorry

/-! ### The main formula in the form printed in the target -/

/-- **(M1, literal form)** For `n ≥ 1`, `N(d) = q^((n² - 3n)/2) ∑_σ ∏_{C ∈ σ} q c_{|C|}(q)`, the sum
over the `d`-zero-sum set partitions. The exponent is an integer and is negative for `n = 1, 2`. -/
theorem prescribed_diag_literal_formula (K : Type*) [Field K] [Fintype K]
    {n : ℕ} (hn : 1 ≤ n) (d : Fin n → K) :
    open Classical in
    (prescribedDiagNilpotentCount K d : ℚ) =
      (Fintype.card K : ℚ) ^ (((n : ℤ) ^ 2 - 3 * n) / 2) *
        ∑ σ : Finpartition (Finset.univ : Finset (Fin n)) with IsZeroSumPartition d σ,
          ∏ C ∈ σ.parts,
            ((Fintype.card K : ℚ) *
              (((connGraphPoly C.card).eval (Fintype.card K : ℤ) : ℤ) : ℚ)) := by
  sorry

/-- **(M1, boundary)** If `∑ d_i ≠ 0`, no set partition is `d`-zero-sum. -/
theorem no_zeroSumPartition_of_trace_ne_zero {K : Type*} [Field K] {n : ℕ} (d : Fin n → K)
    (hd : (∑ i : Fin n, d i) ≠ 0) (σ : Finpartition (Finset.univ : Finset (Fin n))) :
    ¬ IsZeroSumPartition d σ := by
  sorry

/-- **(L3, explicit values)** `J_1 = 1`, `J_2 = 1` and `J_3 = X + 2`. -/
theorem treeInversionPoly_values :
    treeInversionPoly 1 = 1 ∧ treeInversionPoly 2 = 1 ∧
      treeInversionPoly 3 = Polynomial.X + 2 := by
  sorry

/-! ### Further invariants of the counting polynomial (A1) -/

/-- **(A1c, all `n ≥ 1`)** For trace-zero `d`, `deg P_d = (n - 1)²`, and the leading coefficient is
`1` except for `n = 2`, `d = 0`, where it is `2`. -/
theorem prescribedDiagPoly_natDegree_leadingCoeff {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (d : Fin n → K) (hd : (∑ i : Fin n, d i) = 0) :
    open Classical in
    (prescribedDiagPoly d).natDegree = (n - 1) ^ 2 ∧
      (prescribedDiagPoly d).leadingCoeff = if n = 2 ∧ d = 0 then 2 else 1 := by
  sorry

/-- **(A1d) Next coefficient:** for `n ≥ 5` and trace-zero `d` the coefficient of
`X^((n-1)² - (n-1))` is `-n`. -/
theorem prescribedDiagPoly_next_coeff {K : Type*} [Field K] {n : ℕ} (hn : 5 ≤ n)
    (d : Fin n → K) (hd : (∑ i : Fin n, d i) = 0) :
    (prescribedDiagPoly d).coeff ((n - 1) ^ 2 - (n - 1)) = -(n : ℤ) := by
  sorry

/-- **(A1d) Order at `X = 1`:** for `n ≥ 1` and trace-zero `d`, `P_d` vanishes at `1` to order
exactly `n - r`, where `r` is the largest number of blocks of a `d`-zero-sum partition, and the
leading coefficient there is
`∑_{|σ| = r} ∏_{C ∈ σ} |C|^(|C| - 2) > 0`. (A block of size `1` contributes `1`.) -/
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
  sorry

/-! ### Generic diagonals: the connected-graph form and the torus action (B1) -/

/-- **(B1, connected-graph form)** `N(d) = q^(C(n-1, 2)) c_n(q)` for `n ≥ 1` and generic
`d`. -/
theorem generic_diag_formula_connGraph (K : Type*) [Field K] [Fintype K]
    {n : ℕ} (hn : 1 ≤ n) (d : Fin n → K) (hg : IsGenericDiag d) :
    (prescribedDiagNilpotentCount K d : ℤ) =
      (Fintype.card K : ℤ) ^ Nat.choose (n - 1) 2 *
        (connGraphPoly n).eval (Fintype.card K : ℤ) := by
  sorry

/-- **(B1, the torus acts)** Conjugation by an invertible diagonal matrix preserves nilpotency
and the diagonal. -/
theorem torusConj_preserves {K : Type*} [Field K] {n : ℕ} {A B : Matrix (Fin n) (Fin n) K}
    (h : TorusConj A B) :
    (B ^ n = 0 ↔ A ^ n = 0) ∧ Matrix.diag B = Matrix.diag A := by
  sorry

/-- **(B1, free action)** For generic `d`, an invertible diagonal `t` fixes a nilpotent matrix
with diagonal `d` iff `t` is scalar. So `(Kˣ)ⁿ / Kˣ` acts freely. -/
theorem generic_diag_torus_free {K : Type*} [Field K] {n : ℕ} (d : Fin n → K)
    (hg : IsGenericDiag d) (A : Matrix (Fin n) (Fin n) K) (hA : A ^ n = 0)
    (hdiag : Matrix.diag A = d) (t : Fin n → Kˣ) :
    Matrix.diagonal (fun i => (t i : K)) * A * Matrix.diagonal (fun i => ((t i)⁻¹ : K)) = A ↔
      ∀ i j, t i = t j := by
  sorry

/-- **(B1, orbit count)** For `n ≥ 1` and generic `d`, the nilpotent matrices with diagonal `d` form
exactly `q^(C(n-1, 2)) J_n(q)` classes under conjugation by invertible diagonal matrices. -/
theorem generic_diag_torus_orbit_count (K : Type*) [Field K] [Fintype K]
    {n : ℕ} (hn : 1 ≤ n) (d : Fin n → K) (hg : IsGenericDiag d) :
    (Nat.card (Quot fun A B : {A : Matrix (Fin n) (Fin n) K // A ^ n = 0 ∧ Matrix.diag A = d} =>
        TorusConj A.1 B.1) : ℤ) =
      (Fintype.card K : ℤ) ^ Nat.choose (n - 1) 2 *
        (treeInversionPoly n).eval (Fintype.card K : ℤ) := by
  sorry

/-! ### Dependence on the zero-sum partitions (C1) -/

/-- **(C1a)** For `n ≥ 1`, `N(d)` depends only on `q` and on the set of `d`-zero-sum partitions. -/
theorem prescribed_diag_partition_invariance {K₁ K₂ : Type*} [Field K₁] [Fintype K₁]
    [Field K₂] [Fintype K₂] {n : ℕ} (hn : 1 ≤ n) (d₁ : Fin n → K₁) (d₂ : Fin n → K₂)
    (hcard : Fintype.card K₁ = Fintype.card K₂)
    (h : ∀ σ : Finpartition (Finset.univ : Finset (Fin n)),
      IsZeroSumPartition d₁ σ ↔ IsZeroSumPartition d₂ σ) :
    prescribedDiagNilpotentCount K₁ d₁ = prescribedDiagNilpotentCount K₂ d₂ := by
  sorry

/-- **(C1a)** `N(d)` is invariant under permuting the coordinates of `d`. -/
theorem prescribed_diag_perm_invariance (K : Type*) [Field K] [Fintype K] {n : ℕ}
    (d : Fin n → K) (π : Equiv.Perm (Fin n)) :
    prescribedDiagNilpotentCount K (d ∘ π) = prescribedDiagNilpotentCount K d := by
  sorry

/-- **(C1a)** `N(c d) = N(d)` for every nonzero scalar `c`. -/
theorem prescribed_diag_smul_invariance (K : Type*) [Field K] [Fintype K] {n : ℕ}
    (d : Fin n → K) {c : K} (hc : c ≠ 0) :
    prescribedDiagNilpotentCount K (c • d) = prescribedDiagNilpotentCount K d := by
  sorry

/-- **(C1b) Strict monotonicity:** for `n ≥ 1`, if the `d`-zero-sum partitions form a proper subset
of the `d'`-zero-sum partitions, then `N(d) < N(d')`. -/
theorem prescribed_diag_strict_mono (K : Type*) [Field K] [Fintype K] {n : ℕ} (hn : 1 ≤ n)
    (d d' : Fin n → K)
    (hsub : ∀ σ : Finpartition (Finset.univ : Finset (Fin n)),
      IsZeroSumPartition d σ → IsZeroSumPartition d' σ)
    (hne : ∃ σ : Finpartition (Finset.univ : Finset (Fin n)),
      IsZeroSumPartition d' σ ∧ ¬ IsZeroSumPartition d σ) :
    prescribedDiagNilpotentCount K d < prescribedDiagNilpotentCount K d' := by
  sorry

/-- **(C1b) Lower bound:** for `n ≥ 1` and trace-zero `d`,
`N(d) ≥ q^(C(n-1, 2)) (q-1)^(n-1) J_n(q)`, with equality iff `d` is generic. -/
theorem prescribed_diag_ge_generic (K : Type*) [Field K] [Fintype K] {n : ℕ} (hn : 1 ≤ n)
    (d : Fin n → K) (hd : (∑ i : Fin n, d i) = 0) :
    (Fintype.card K : ℤ) ^ Nat.choose (n - 1) 2 * ((Fintype.card K : ℤ) - 1) ^ (n - 1) *
        (treeInversionPoly n).eval (Fintype.card K : ℤ) ≤ prescribedDiagNilpotentCount K d ∧
      ((prescribedDiagNilpotentCount K d : ℤ) =
        (Fintype.card K : ℤ) ^ Nat.choose (n - 1) 2 * ((Fintype.card K : ℤ) - 1) ^ (n - 1) *
          (treeInversionPoly n).eval (Fintype.card K : ℤ) ↔ IsGenericDiag d) := by
  sorry

/-! ### Geometry of the scheme `𝒩_d` (A2)

The statements hold over an arbitrary field `F`, so over an algebraic closure of `F_q` too. -/

/-- **(A2, points)** Over every extension `L` of `F`, a matrix with trace-zero diagonal `d` is a
zero of the ideal `(e_2, …, e_n)` iff it is nilpotent. -/
theorem nilpotentIdeal_zeros {F L : Type*} [Field F] [Field L] [Algebra F L] {n : ℕ}
    (d : Fin n → F) (hd : (∑ i : Fin n, d i) = 0) (A : Matrix (Fin n) (Fin n) L)
    (hA : Matrix.diag A = fun i => algebraMap F L (d i)) :
    (∀ f ∈ nilpotentIdeal d, MvPolynomial.aeval (fun p : OffDiag n => A p.1.1 p.1.2) f = 0) ↔
      A ^ n = 0 := by
  sorry

/-- **(A2) Geometric integrality:** for `n ≥ 3` and trace-zero `d`, the coordinate ring of `𝒩_d`
stays an integral domain after every extension of the base field. In particular `𝒩_d` is
geometrically irreducible. -/
theorem nilpotentCoordRing_geometrically_integral {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n)
    (d : Fin n → F) (hd : (∑ i : Fin n, d i) = 0)
    (L : Type*) [Field L] [Algebra F L] :
    IsDomain (TensorProduct F L (NilpotentCoordRing d)) := by
  sorry

/-- **(A2) Dimension and complete intersection:** for `n ≥ 1` and trace-zero `d`, `𝒩_d` has
dimension `(n - 1)²`, which is the dimension `n² - n` of the ambient affine space minus the number
`n - 1` of the defining equations. -/
theorem nilpotentCoordRing_dimension {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (d : Fin n → F) (hd : (∑ i : Fin n, d i) = 0) :
    ringKrullDim (NilpotentCoordRing d) = (((n - 1) ^ 2 : ℕ) : WithBot ℕ∞) ∧
      ringKrullDim (MvPolynomial (OffDiag n) F) =
        ringKrullDim (NilpotentCoordRing d) + ((n - 1 : ℕ) : WithBot ℕ∞) := by
  sorry

/-- **(A2) Smooth locus:** for `n ≥ 3` and trace-zero `d`, `𝒩_d` is smooth over `F` at a point
iff `A^(n-1) ≠ 0` there, and there are such points. -/
theorem nilpotentCoordRing_smoothLocus {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n)
    (d : Fin n → F) (hd : (∑ i : Fin n, d i) = 0) :
    Algebra.smoothLocus F (NilpotentCoordRing d) =
        {p | ∃ i j, (universalMatrix d ^ (n - 1)) i j ∉ p.asIdeal} ∧
      (Algebra.smoothLocus F (NilpotentCoordRing d)).Nonempty := by
  sorry

/-- **(A2, `n = 2`, `d = 0`) Two lines:** the scheme is `x₀₁ x₁₀ = 0`; its irreducible components
are the two distinct lines `x₀₁ = 0` and `x₁₀ = 0`, each of dimension `1`. -/
theorem two_by_two_zero_diag_two_lines (F : Type*) [Field F] :
    let b : MvPolynomial (OffDiag 2) F := MvPolynomial.X ⟨(0, 1), zero_ne_one⟩
    let c : MvPolynomial (OffDiag 2) F := MvPolynomial.X ⟨(1, 0), one_ne_zero⟩
    nilpotentIdeal (fun _ : Fin 2 => (0 : F)) = Ideal.span {b * c} ∧
      (nilpotentIdeal (fun _ : Fin 2 => (0 : F))).minimalPrimes =
        {Ideal.span {b}, Ideal.span {c}} ∧
      Ideal.span {b} ≠ Ideal.span {c} ∧
      ringKrullDim (MvPolynomial (OffDiag 2) F ⧸ Ideal.span {b}) = 1 ∧
      ringKrullDim (MvPolynomial (OffDiag 2) F ⧸ Ideal.span {c}) = 1 := by
  sorry

/-- **(A2, `n = 2`, `a ≠ 0`)** `𝒩_(a,-a)` is `x₀₁ x₁₀ = -a²`. It is isomorphic to the punctured
line `𝔾_m = Spec F[T, T⁻¹]`, smooth, of dimension `1`, and geometrically integral. -/
theorem two_by_two_nonzero_diag (F : Type*) [Field F] (a : F) (ha : a ≠ 0) :
    nilpotentIdeal ![a, -a] =
        Ideal.span {MvPolynomial.X ⟨(0, 1), zero_ne_one⟩ * MvPolynomial.X ⟨(1, 0), one_ne_zero⟩ +
          MvPolynomial.C (a ^ 2)} ∧
      Nonempty (NilpotentCoordRing ![a, -a] ≃ₐ[F] LaurentPolynomial F) ∧
      Algebra.smoothLocus F (NilpotentCoordRing ![a, -a]) = Set.univ ∧
      ringKrullDim (NilpotentCoordRing ![a, -a]) = 1 ∧
      ∀ (L : Type*) [Field L] [Algebra F L],
        IsDomain (TensorProduct F L (NilpotentCoordRing ![a, -a])) := by
  sorry

end NilpotentMatricesPrescribedDiagonalCount
