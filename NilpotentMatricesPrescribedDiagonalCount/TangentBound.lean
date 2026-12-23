/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NilpotentMatricesPrescribedDiagonalCount.NilpotentCommutant
public import NilpotentMatricesPrescribedDiagonalCount.TrdegBound
public import NilpotentMatricesPrescribedDiagonalCount.ZeroLocus

/-!
# The dimension of the scheme of nilpotent matrices with a given diagonal is at most `(n - 1)²`

A derivation `Δ` of a field sends a nilpotent matrix `A` to a matrix `Δ(A)` that is trace-orthogonal
to the commutant of `A`: in a chain basis `A` has entries `0` and `1`, so `Δ(A)` is a commutator
with `A`. If each diagonal entry of `A` lies in the kernel of `Δ`, then `Δ(A)` has zero diagonal.
For `n ≥ 1`, trace-zero `d` and a perfect base field, this and the dimension count for the commutant
bound the coheight of every prime that contains the ideal of `𝒩_d`, with a gain of one on the locus
`A ^ (n - 1) = 0`.
-/

@[expose] public section

set_option autoImplicit false

namespace NilpotentMatricesPrescribedDiagonalCount

open Module

universe u v

section Trace

variable {F : Type u} [Field F] {K : Type v} [Field K] [Algebra F K]

/-- The Leibniz rule for matrices. -/
theorem derivation_map_mul {l m n : Type*} [Fintype m] (Δ : Derivation F K K)
    (M : Matrix l m K) (N : Matrix m n K) :
    (M * N).map Δ = M.map Δ * N + M * N.map Δ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- The derivative of a nilpotent matrix is trace-orthogonal to its commutant. -/
theorem trace_derivation_mul_eq_zero {n m : ℕ} (Δ : Derivation F K K)
    (A : Matrix (Fin n) (Fin n) K) (hA : A ^ m = 0) {Y : Matrix (Fin n) (Fin n) K}
    (hY : Y ∈ matCommutant A) : (A.map Δ * Y).trace = 0 := by
  classical
  have hφ : A.toLin' ^ m = 0 := by rw [← Matrix.toLin'_pow, hA, map_zero]
  obtain ⟨d, k, b, hb⟩ := exists_chain_basis A.toLin' hφ
  let e := Pi.basisFun K (Fin n)
  let g : Matrix (Fin n) (Σ i, Fin (k i)) K := e.toMatrix b
  let h : Matrix (Σ i, Fin (k i)) (Fin n) K := b.toMatrix e
  have hgh : g * h = 1 := e.toMatrix_mul_toMatrix_flip b
  have hhg : h * g = 1 := b.toMatrix_mul_toMatrix_flip e
  have hN : h * A * g = LinearMap.toMatrix b b A.toLin' := by
    have h1 : LinearMap.toMatrix e e A.toLin' = A := by
      rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
    have h2 := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b e b e A.toLin'
    rw [h1] at h2
    exact h2
  have hΔN : (h * A * g).map Δ = 0 := by
    ext y x
    rw [hN, Matrix.map_apply, LinearMap.toMatrix_apply]
    obtain ⟨i, a⟩ := x
    rw [hb]
    split_ifs with hc
    · rw [b.repr_self, Finsupp.single_apply]
      split_ifs <;> simp
    · simp
  have hg : A * g = g * (h * A * g) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hgh, Matrix.one_mul]
  have h1 : A.map Δ * g + A * g.map Δ = g.map Δ * (h * A * g) := by
    rw [← derivation_map_mul, hg, derivation_map_mul, hΔN, Matrix.mul_zero, add_zero]
  have h2 : A.map Δ = g.map Δ * h * A - A * (g.map Δ * h) := by
    have h3 : (A.map Δ * g + A * g.map Δ) * h = g.map Δ * (h * A * g) * h := by rw [h1]
    rw [Matrix.add_mul] at h3
    have h4 : g.map Δ * (h * A * g) * h = g.map Δ * h * A := by
      simp only [Matrix.mul_assoc]
      rw [hgh, Matrix.mul_one]
    rw [h4, Matrix.mul_assoc, hgh, Matrix.mul_one] at h3
    rw [← h3, Matrix.mul_assoc]
    abel
  have hY' : A * Y = Y * A := hY
  rw [h2, sub_mul, Matrix.trace_sub, Matrix.mul_assoc _ A Y, hY', ← Matrix.mul_assoc,
    Matrix.trace_mul_comm _ A, ← Matrix.mul_assoc, sub_self]

end Trace

/-- **Dimension bound.** Over a perfect field, for `n ≥ 1` and trace-zero `d`, every prime
containing the ideal of `𝒩_d` has coheight at most `(n - 1)²`, and strictly less if it contains the
entries of the `(n - 1)`-st power. -/
theorem coheight_le_of_nilpotentIdeal_le {F : Type u} [Field F] [PerfectField F] {n : ℕ}
    (hn : 1 ≤ n) (d : Fin n → F) (hd : (∑ i : Fin n, d i) = 0)
    (p : PrimeSpectrum (MvPolynomial (OffDiag n) F)) (hp : nilpotentIdeal d ≤ p.asIdeal) :
    Order.coheight p ≤ (((n - 1) ^ 2 : ℕ) : ℕ∞) ∧
      ((∀ i j, (genericMatrix d ^ (n - 1)) i j ∈ p.asIdeal) →
        Order.coheight p + 1 ≤ (((n - 1) ^ 2 : ℕ) : ℕ∞)) := by
  let R := MvPolynomial (OffDiag n) F ⧸ p.asIdeal
  let K := FractionRing R
  let ψ : MvPolynomial (OffDiag n) F →ₐ[F] K :=
    (IsScalarTower.toAlgHom F R K).comp (Ideal.Quotient.mkₐ F p.asIdeal)
  have hψ : ∀ f, ψ f = 0 ↔ f ∈ p.asIdeal := by
    intro f
    change algebraMap R K (Ideal.Quotient.mk p.asIdeal f) = 0 ↔ _
    rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  let A : Matrix (Fin n) (Fin n) K := (genericMatrix d).map ψ
  have hdiag : Matrix.diag A = fun i => algebraMap F K (d i) := by
    funext i
    simp only [A, Matrix.diag_apply, Matrix.map_apply, genericMatrix, Matrix.of_apply, ne_eq,
      not_true_eq_false, dite_false]
    exact ψ.commutes (d i)
  have hoff : ∀ q : OffDiag n, A q.1.1 q.1.2 = ψ (MvPolynomial.X q) := by
    rintro ⟨⟨i, j⟩, hij⟩
    have hij' : i ≠ j := hij
    simp [A, genericMatrix, hij']
  have hae : (MvPolynomial.aeval (fun q : OffDiag n => A q.1.1 q.1.2) :
      MvPolynomial (OffDiag n) F →ₐ[F] K) = ψ := by
    ext q
    rw [MvPolynomial.aeval_X, hoff]
  have hA : A ^ n = 0 := by
    rw [← nilpotentIdeal_zeros d hd A hdiag, hae]
    exact fun f hf => (hψ f).mpr (hp hf)
  have hW := coheight_le_finrank_of_derivation p (commutantPerp A) (by
    intro Δ Y hY
    have h1 : offDiagMatrix (fun q : OffDiag n => Δ (ψ (MvPolynomial.X q))) = A.map Δ := by
      ext i j
      simp only [offDiagMatrix, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.map_apply]
      split_ifs with hij
      · rw [← hoff ⟨(i, j), hij⟩]
      · obtain rfl := not_not.mp hij
        have := congrFun hdiag i
        rw [Matrix.diag_apply] at this
        rw [this, Δ.map_algebraMap]
    change (offDiagMatrix (fun q : OffDiag n => Δ (ψ (MvPolynomial.X q))) * Y).trace = 0
    rw [h1]
    exact trace_derivation_mul_eq_zero Δ A hA hY)
  obtain ⟨h1, h2⟩ := finrank_commutantPerp_le hn A hA
  refine ⟨hW.trans (by exact_mod_cast h1), fun hpow => ?_⟩
  have h0 : A ^ (n - 1) = 0 := by
    have h3 : A ^ (n - 1) = (genericMatrix d ^ (n - 1)).map ψ :=
      (map_pow (ψ.toRingHom.mapMatrix) (genericMatrix d) (n - 1)).symm
    rw [h3]
    ext i j
    exact (hψ _).mpr (hpow i j)
  exact (add_le_add_left hW 1).trans (by exact_mod_cast h2 h0)

end NilpotentMatricesPrescribedDiagonalCount
