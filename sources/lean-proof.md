# Where the Lean proof differs from `proof.md`

## Statements and the counting formula

Most proofs follow `proof.md`. The count is zero if the diagonal sum is nonzero. The coefficient and order assertions about $P_d$ and the geometric assertions about the nilpotent fibre below assume $n\ge 1$ and $\sum_i d_i=0$ throughout. The integral and smooth locus assertions in A2 require $n\ge 3$, with size two treated separately. A generic diagonal has sum zero and no nonempty proper subset of sum zero.

- **Fine–Herstein count.** As in `proof.md`, the theorem is proved, not cited (`FineHerstein.lean`).
- **Tree-inversion identity.** `proof.md` uses a bijection by depth-first search. `GraphTreeInversion.lean` instead proves a recurrence for $c_m$ and one for $J_m$, both for $m \ge 2$, and compares them by induction.
- **Normalization.** The Potts identity is stated after multiplying by $q^n$, so no exponent is negative. The first form of the set-partition formula uses an integer exponent over $\mathbb{Q}$.
- **Torus action.** An action of the quotient $(\mathbb{F}_q^\times)^n/\mathbb{F}_q^\times$ is free exactly when every element of $(\mathbb{F}_q^\times)^n$ that fixes a point is a scalar. The Lean theorem states the second form. Orbits of the quotient are the orbits of $(\mathbb{F}_q^\times)^n$.
- **The scheme.** The coordinate ring is the polynomial ring in the off-diagonal entries modulo the coefficients of $X^0, \dots, X^{n-2}$ in the characteristic polynomial of the generic matrix. Up to sign these are $e_n, \dots, e_2$. The trace $e_1 = \sum d_i$ must be zero for these equations to describe nilpotent matrices.

## Corollary A1

- **Next coefficient.** For $n \ge 4$ and $\sum d_i = 0$, `prescribedDiagPoly_top_decomposition` writes $P_d$ as the one-block term, plus one two-block term $\{i\}, [n] \setminus \{i\}$ for each zero entry $d_i$, plus a remainder of degree at most $(n-1)^2 - (2n-5)$. For $n \ge 5$ the remainder does not reach degree $(n-1)^2 - (n-1)$. The two-block terms have coefficient $0$ there, and the one-block term has $-n$.
- **Order at $X = 1$.** Mathlib `v4.35.0` does not have Cayley's formula, so `OrderAtOne.lean` proves $J_m(1) = m^{m-2}$. It evaluates the recurrence `treeInversionPoly_kreweras` at $X = 1$ and applies Abel's binomial identity, which is also proved there. Since $c_m = (X-1)^{m-1} J_m$, a partition $\sigma$ contributes $(X-1)^{n-|\sigma|}$ times a polynomial whose value at $1$ is $\prod_{C \in \sigma} |C|^{|C|-2}$.

## Corollary A2

`proof.md` counts points over all finite extensions and applies the Lang–Weil estimate. The Lean proof uses neither. It works over every field and assumes no external result. Let $n \ge 1$ and $\sum d_i = 0$. Let $R$ be the coordinate ring over a field $F$, and $A$ the universal matrix.

1. **Upper bound for the dimension** (`NilpotentBasis.lean`, `NilpotentCommutant.lean`, `TrdegBound.lean`, `TangentBound.lean`). Let $F$ be perfect, $\mathfrak{p}$ a prime of the polynomial ring that contains the ideal of $\mathcal{N}_d$, and $K$ its residue field. The coheight of $\mathfrak{p}$ is at most the dimension of the space of $F$-derivations of $K$. A derivation $\Delta$ is determined by the matrix $\Delta(A)$. This matrix has zero diagonal and is trace-orthogonal to the commutant of $A$. The commutant and the diagonal matrices together span at least $2n - 1$ dimensions, and at least $2n$ if $A^{n-1} = 0$. So the coheight is at most $n^2 - (2n - 1) = (n-1)^2$, and strictly less if $A^{n-1} = 0$ at $\mathfrak{p}$.
2. **Unmixedness** (`Unmixed.lean`, `UnmixedPoly.lean`, `Dimension.lean`). The ideal has $n-1$ generators in $n(n-1)$ variables. Over an algebraically closed field, step 1 and a depth argument show that every associated prime of $R$ has coheight at least $(n-1)^2$. This gives the dimension. The dimension over any field follows by integral base change to an algebraic closure.
3. **Charts** (`RowExpansion.lean`, `Charts.lean`). Fix a row $i$. The $n-1$ equations are affine-linear in the $n-1$ off-diagonal entries of row $i$. Their coefficient matrix is a cofactor matrix that does not involve row $i$. Let $\delta_i$ be its determinant. Where $\delta_i$ is invertible, the other rows determine row $i$, so $R_{\delta_i}$ is a localization of a polynomial ring in $(n-1)^2$ variables. At a nilpotent matrix, $A^{n-1} e_i \ne 0$ implies $\delta_i \ne 0$. Lean also proves the converse for $n \ge 2$.
4. **Charts meet** (`ChartsMeet.lean`). For $n \ge 3$ and each index $m$ there is a nilpotent matrix with diagonal $d$ and $A^{n-1} e_i \ne 0$ for all $i \ne m$. Up to a swap of two indices it is a conjugate of the shift matrix by a unitriangular matrix. So any two charts have a common point.
5. **Integrality** (`Irreducible.lean`, `BaseChange.lean`). Let $n \ge 3$. Over an algebraically closed field, steps 1 and 2 show that no associated prime of $R$ contains all entries of $A^{n-1}$. So each one misses some $\delta_i$, and then it is the kernel of chart $i$. By step 4 these kernels agree, and the ideal of $\mathcal{N}_d$ equals this one prime. For an extension $L/F$, the ring $L \otimes_F R$ is the coordinate ring over $L$, which embeds in the one over an algebraic closure of $L$.
6. **Smooth locus** (`TangentAtPoint.lean`, `SmoothLocus.lean`). Let $n \ge 3$. A point with $A^{n-1} \ne 0$ lies in a chart, so it is smooth. At a smooth point the module of differentials is free near the point. Its rank equals the dimension of the space of derivations of the function field and is at most $(n-1)^2$. Lean uses this rank as an upper bound on the dimension of any space of tangent vectors realized by derivations. Where $A^{n-1} = 0$, the constant coefficient of the characteristic polynomial has zero differential, so the tangent space has dimension at least $(n-1)^2 + 1$. So such a point is not smooth.

For $n = 2$, `TwoByTwo.lean` computes with the polynomial ring in two variables and with Laurent polynomials.

## Each argument of `proof.md` in Lean

The table follows `proof.md` from start to end. "Proved" means that the named theorem states the argument, or that its proof contains it. "Replaced" means that Lean reaches the same conclusion another way, and the named theorems give that way. Throughout $n \ge 1$ and $m \ge 1$, and $\sum d_i = 0$ in Sections 3.5 and 3.6. The theorems themselves carry the exact hypotheses. The theorems of `Challenge.lean` do not use `FurtherLemmas.lean`, which proves statements of `proof.md` that the other files go around.

| Section of `proof.md` | Argument | Status | Lean |
|---|---|---|---|
| 3.1 | Fitting decomposition, its converse, and the count of nilpotent matrices | proved | `fine_herstein_count`, with `conj_prodMap_pow` |
| 3.1 | Number of ordered pairs of complementary subspaces, and the ratio of the orders of $GL_m$ and $GL_{m-1}$ | proved | `card_isCompl_mul_card_GL`, `card_GL_succ` |
| 3.2 | Every finite field $\mathbb{F}_q$ admits a nontrivial complex additive character. For any such $\psi$ and injective $\mathrm{ord}\colon\mathbb{F}_q\to\mathbb{N}$, the sum $\sum_{X\in\mathfrak{u}}\psi(\operatorname{tr}(XA))$ equals $q^{e(D)}$ for $A\in\mathfrak{p}$ and $0$ otherwise. | proved | `exists_nontrivial_addChar_complex`, `sum_uMat_trace_addChar` |
| 3.2 | $H(gMg^{-1}) = H(M)$ | proved | `sum_nilpotent_addChar_conj` |
| 3.2 | A permutation matrix groups equal entries of $D$ | replaced | An injective order on the field sorts the values of $t$, so no permutation is needed: `uMat`, `pMat` and `parabolic_fourier_nilpotent` |
| 3.2 | $U = I_n + \mathfrak{u}$ consists of invertible matrices, and $\mathfrak{u}$ has $q^{e(D)}$ elements | proved | `one_add_mul_uInv`, `card_uMat_eq` |
| 3.2 | $X^r = 0$ for $X \in \mathfrak{u}$ and $r$ blocks | replaced | `uMat_pow_n_eq_zero` gives $X^n = 0$, which suffices for the inverse |
| 3.2 | Conjugation by $U$ runs over $D + \mathfrak{u}$, and averaging leaves the matrices of $\mathfrak{p}$ | proved | `uMat_conj_sub_diag`, `uMat_conj_injective`, `sum_uMat_trace_addChar`, `parabolic_fourier_nilpotent` |
| 3.2 | A matrix of $\mathfrak{p}$ is nilpotent exactly when its diagonal blocks are, and then $\operatorname{tr}(DA) = 0$ | proved | `pMat_nilpotent_block_iff`, `nilpotent_trace_eq_zero`. Powers of the blocks replace the flag |
| 3.3 | Nonzero diagonal sum gives $N(d) = 0$ and no zero-sum partition | proved | `prescribed_diag_zero_of_trace_ne_zero`, `no_zeroSumPartition_of_trace_ne_zero` |
| 3.3 | Fourier inversion and the expansion over spanning subgraphs | proved | `fourier_inversion_complex`, `prescribed_diag_spanning_subgraph_formula` |
| 3.3 | Grouping the graphs by their components | proved | `sum_graphs_with_compPartition`, `isZeroSumPartition_compPartition_iff`, `prescribed_diag_set_partition_formula`, `prescribed_diag_literal_formula` |
| 3.4 | Recurrence for $c_m$ | proved | `sum_all_graphs_eq_X_pow`, `connGraphPoly_recurrence` |
| 3.4 | Depth-first search, the back-edges $\mathcal{B}(T)$, the fibers of $\tau$ and the sum over them | replaced | `connGraphPoly_kreweras` and `treeInversionPoly_kreweras` are recurrences for $c_m$ and $J_m$, $m \ge 2$. Induction on $m$ with them proves `connGraphPoly_eq_treeInversionPoly` |
| 3.4 | Values of $c_m$ and $J_m$ for $m \le 3$ | proved | `connGraphPoly_one`, `connGraphPoly_two`, `connGraphPoly_three`, `treeInversionPoly_values`. The values of $J_m$ come from those of $c_m$, not from a list of trees |
| 3.5, part 1 | Sum over functions $f : [n] \to \mathbb{F}_q$ | proved | `zeroDiag_potts_formula` |
| 3.5, part 2 | The polynomial does not change under field extension | proved | `prescribed_diag_extension_poly` |
| 3.5, part 2 | $c_4$, expanded and factored | proved | `connGraphPoly_four`, `connGraphPoly_four_factored` |
| 3.5, part 2 | $Z_1, \dots, Z_4$ from the numbers of partitions of each block-size type | replaced | `zeroDiagAux_recurrence` and `X_mul_zeroDiagPoly` give `zeroDiagPoly_one` to `zeroDiagPoly_four` without the types |
| 3.5, part 3 | $c_m$ is monic of degree $\binom m2$, and each summand $T_\sigma$ is monic of the stated degree | proved | `connGraphPoly_monic_and_natDegree`, `partition_term_monic_and_natDegree`, `choose_pred_add_choose_eq_sq` |
| 3.5, part 3 | For $n \ge 3$ only the one-block partition reaches the top degree. The argument uses the largest block | replaced | `partition_degree_lt_of_ne_indiscrete` proves the same strict inequality from `partition_degree_drop_bound`. It gives `prescribedDiagPoly_degree_and_monic`, and `prescribedDiagPoly_natDegree_leadingCoeff` covers $n \le 2$ |
| 3.5, part 4 | Lowest coefficient | proved | `connGraphPoly_eval_zero`, `prescribedDiagPoly_lowest_coeff` |
| 3.5, part 4 | The disconnected graphs with the most edges, and the second term of $c_m$ | replaced | `connGraphPoly_top_gap` reads the coefficients off the recurrence for $c_m$, for $m \ge 3$, without classifying the graphs |
| 3.5, part 4 | Moving a vertex between two blocks, and the partition type with the smallest degree drop for a given number of blocks | replaced | `partition_degree_drop_bound` proves the lower bound $(r-1)(n-1-\frac r2)$ for the drop of every partition with $r$ blocks. `partition_degree_drop_ge` proves the bound $2n-5$ for $n \ge 4$ and all partitions except the one-block and the $\{i\}, [n] \setminus \{i\}$ partitions. The equality cases are not needed |
| 3.5, part 4 | Spectral gap and next coefficient | proved | `prescribedDiagPoly_top_decomposition`, `prescribedDiagPoly_spectral_gap`, `prescribedDiagPoly_next_coeff` |
| 3.5, part 4 | Order of vanishing at $X = 1$ | proved | `treeInversionPoly_eval_one`, `prescribedDiagPoly_order_at_one` |
| 3.5, part 4 | $r_{\max}(d) = n$ exactly for $d = 0$ | proved | `maxZeroSumParts_eq_iff` |
| 3.5, part 4 | $P_d(1) = \mathbf{1}[d = 0]$ | proved | `prescribedDiagPoly_eval_one` evaluates the sum directly. Only the partition into single elements contributes at $1$, and it is zero-sum exactly for $d = 0$ |
| 3.6 | The equations $e_2 = \dots = e_n = 0$ cut out the nilpotent matrices | proved | `nilpotentIdeal_zeros`, through the characteristic polynomial instead of eigenvalues |
| 3.6, step 1 | $\mathcal{N}_d$ is not empty | proved | `exists_regular_nilpotent_prescribed_diag`, `nilpotentCoordRing_nontrivial` |
| 3.6, step 1 | Each component has dimension at least $(n-1)^2$, by Krull's height theorem | replaced | `le_coheight_of_associatedPrime_coordRing` proves this bound for every associated prime over an algebraically closed field |
| 3.6, step 2 | Projective closures, the Lang–Weil estimate, intersections of components and the comparison of leading terms | replaced | `nilpotentCoordRing_dimension` gives the dimension from `ringKrullDim_coordRing_le` and the bound in the row above. `exists_point_in_charts`, `ker_chartParam_le` and `nilpotentIdeal_isPrime_of_isAlgClosed` give one component for $n \ge 3$ |
| 3.6, step 3 | Complete intersection, Cohen–Macaulay property, and reducedness from one smooth point | replaced | `nilpotentCoordRing_dimension` gives codimension $n-1$ for $n-1$ equations. `nilpotentIdeal_isPrime_of_isAlgClosed` proves directly that the ideal is prime, and `nilpotentCoordRing_geometrically_integral` extends this to every field, for $n \ge 3$ |
| 3.6, step 3 | Entries of the adjugate of $tI_n - A_0$ | proved | `rowCofactor_coeff_of_nilpotent` |
| 3.6, step 3 | The differentials of $e_2, \dots, e_n$ at $A_0$, and their linear independence exactly for $A_0^{n-1} \ne 0$ | replaced | If $A_0^{n-1} \ne 0$, `cofactorMatrix_det_ne_zero` puts the point in a chart, and `mem_smoothLocus_of_pow_notMem` makes it smooth. If $A_0^{n-1} = 0$, `differentialAt_coeff_zero` and `lt_finrank_tangentAt` give a tangent space of dimension more than $(n-1)^2$, for $n \ge 2$. `nilpotentCoordRing_smoothLocus` is the full equality for $n \ge 3$ |
| 3.6, step 3 | Characteristic polynomial of the Hessenberg matrix $A(d)$ | proved | `hessenbergMat_charpoly` |
| 3.6, step 3 | The products $\prod_{i>j} (t - d_i)$, $j = 2, \dots, n$, are monic of distinct degrees and form a basis of the polynomials of degree at most $n-2$, for $n \ge 2$ | proved | `suffixProd_monic`, `suffixProd_natDegree`, `exists_coeffs_suffixProd`, `suffixProd_coeffs_unique` |
| 3.6, step 3 | The entries $c_2, \dots, c_n$ of $A(d)$ exist and are unique | proved | `existsUnique_hessenbergMat` |
| 3.6, step 3 | $A(d)^{n-1} \ne 0$ | proved | `hessenbergMat_pow_subdiag`, `exists_regular_nilpotent_prescribed_diag` |
| 3.6 | The case $n = 2$ | proved | `nilpotent_2x2_iff`, `two_by_two_zero_diag_two_lines`, `two_by_two_nonzero_diag` |
| 3.7 | For generic $d$ only the one-block partition is zero-sum, and the two formulas | proved | `eq_oneBlock_of_generic`, `generic_diag_formula_connGraph`, `generic_diag_formula` |
| 3.7 | Conjugation by the torus keeps the diagonal and nilpotency | proved | `torusAct_apply`, `torusConj_preserves` |
| 3.7 | $t$ fixes $A$ exactly when $t$ is constant on each component of the support graph | proved | `torusAct_eq_self_iff_reachable` |
| 3.7 | For nilpotent $A$ the diagonal entries sum to zero on each component | proved | `sum_diag_component_eq_zero` |
| 3.7 | For generic $d$ and nilpotent $A$ with diagonal $d$ the support graph of $A$ is connected | proved | `supportGraph_connected` |
| 3.7 | For generic $d$ and nilpotent $A$ with diagonal $d$ the stabilizer is the group of scalars | proved | `generic_diag_torus_free` does not use the support graph. If $t$ fixes $A$ and is not scalar, the projection onto one level set of $t$ commutes with $A$. Its product with $A$ is nilpotent and has trace zero. This trace is the sum of $d$ over a proper nonempty subset, against genericity |
| 3.7 | Number of orbits | proved | `generic_diag_torus_orbit_count`, by Burnside's lemma |
| 3.8, part 1 | Invariance under equal zero-sum subsets, permutations and nonzero scaling | proved | `prescribed_diag_subset_invariance`, `prescribed_diag_partition_invariance`, `prescribed_diag_perm_invariance`, `prescribed_diag_smul_invariance`. The last two map matrices to matrices |
| 3.8, part 2 | Positive terms, strict increase under proper inclusion of zero-sum partition families, the lower bound for trace zero with equality exactly for generic diagonals, and the unique maximum at zero for size at least two | proved | `connGraphPoly_eval_pos`, `partTerm_pos`, `prescribed_diag_strict_mono`, `prescribed_diag_ge_generic`, `prescribed_diag_le_zeroDiag` |
| 3.8, part 3 | Total sum over all diagonals | proved | `prescribed_diag_sum_total` sorts the nilpotent matrices by their diagonal and applies `fine_herstein_count` |
| 3.8, part 3 | Second derivation of the total sum, in parentheses | replaced | The row above. Its count of the $q^{n-r}$ diagonals with sum zero on each of the $r$ components of a fixed graph is `card_diagonals_zero_on_components` |
