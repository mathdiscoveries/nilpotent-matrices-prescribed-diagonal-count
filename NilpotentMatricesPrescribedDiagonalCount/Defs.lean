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
# Definitions for nilpotent matrices over `F_q` with a prescribed diagonal

The definitions used in the statements, imported by the proof modules.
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

end NilpotentMatricesPrescribedDiagonalCount
