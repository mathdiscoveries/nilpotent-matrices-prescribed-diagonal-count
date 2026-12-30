# Formalization status (`NilpotentMatricesPrescribedDiagonalCount`)

**Remaining barriers: 0 of 49 compared theorems. External hypotheses: 0.**

`Challenge.lean` specifies 49 theorems with placeholder proofs (`sorry`). The implementation library `NilpotentMatricesPrescribedDiagonalCount` imported by `Solution.lean` proves all 49 corresponding statements; those library proofs use only `propext`, `Classical.choice` and `Quot.sound`, contain no `sorry` and no `native_decide`, and assume no external result.

## All compared theorems

| # | Compared theorem | Status | Module |
|---|---|---|---|
| 1 | `fine_herstein_count` | proved | `NilpotentMatricesPrescribedDiagonalCount/FineHerstein.lean` |
| 2 | `parabolic_fourier_nilpotent` | proved | `NilpotentMatricesPrescribedDiagonalCount/ParabolicFourier.lean` |
| 3 | `prescribed_diag_zero_of_trace_ne_zero` | proved | `NilpotentMatricesPrescribedDiagonalCount/ParabolicFourier.lean` |
| 4 | `prescribed_diag_spanning_subgraph_formula` | proved | `NilpotentMatricesPrescribedDiagonalCount/ParabolicFourier.lean` |
| 5 | `prescribed_diag_set_partition_formula` | proved | `NilpotentMatricesPrescribedDiagonalCount/ParabolicFourier.lean` |
| 6 | `prescribed_diag_extension_poly` | proved | `NilpotentMatricesPrescribedDiagonalCount/ParabolicFourier.lean` |
| 7 | `connGraphPoly_recurrence` | proved | `NilpotentMatricesPrescribedDiagonalCount/GraphTreeInversion.lean` |
| 8 | `connGraphPoly_eq_treeInversionPoly` | proved | `NilpotentMatricesPrescribedDiagonalCount/GraphTreeInversion.lean` |
| 9 | `connGraphPoly_one` | proved | `NilpotentMatricesPrescribedDiagonalCount/GraphTreeInversion.lean` |
| 10 | `connGraphPoly_two` | proved | `NilpotentMatricesPrescribedDiagonalCount/GraphTreeInversion.lean` |
| 11 | `connGraphPoly_three` | proved | `NilpotentMatricesPrescribedDiagonalCount/GraphTreeInversion.lean` |
| 12 | `zeroDiag_potts_formula` | proved | `NilpotentMatricesPrescribedDiagonalCount/ParabolicFourier.lean` |
| 13 | `zeroDiagNilpotentCount_eq_eval` | proved | `NilpotentMatricesPrescribedDiagonalCount/ParabolicFourier.lean` |
| 14 | `zeroDiagPoly_one` | proved | `NilpotentMatricesPrescribedDiagonalCount/PolyInvariants.lean` |
| 15 | `zeroDiagPoly_two` | proved | `NilpotentMatricesPrescribedDiagonalCount/PolyInvariants.lean` |
| 16 | `zeroDiagPoly_three` | proved | `NilpotentMatricesPrescribedDiagonalCount/PolyInvariants.lean` |
| 17 | `zeroDiagPoly_four` | proved | `NilpotentMatricesPrescribedDiagonalCount/PolyInvariants.lean` |
| 18 | `prescribedDiagPoly_degree_and_monic` | proved | `NilpotentMatricesPrescribedDiagonalCount/PolyInvariants.lean` |
| 19 | `zeroDiagPoly_degree_and_monic` | proved | `NilpotentMatricesPrescribedDiagonalCount/PolyInvariants.lean` |
| 20 | `prescribedDiagPoly_lowest_coeff` | proved | `NilpotentMatricesPrescribedDiagonalCount/PolyInvariants.lean` |
| 21 | `prescribedDiagPoly_spectral_gap` | proved | `NilpotentMatricesPrescribedDiagonalCount/PolyInvariants.lean` |
| 22 | `prescribedDiagPoly_eval_one` | proved | `NilpotentMatricesPrescribedDiagonalCount/PolyInvariants.lean` |
| 23 | `generic_diag_formula` | proved | `NilpotentMatricesPrescribedDiagonalCount/Main.lean` |
| 24 | `prescribed_diag_subset_invariance` | proved | `NilpotentMatricesPrescribedDiagonalCount/Main.lean` |
| 25 | `prescribed_diag_le_zeroDiag` | proved | `NilpotentMatricesPrescribedDiagonalCount/Main.lean` |
| 26 | `prescribed_diag_sum_total` | proved | `NilpotentMatricesPrescribedDiagonalCount/Main.lean` |
| 27 | `exists_regular_nilpotent_prescribed_diag` | proved | `NilpotentMatricesPrescribedDiagonalCount/Hessenberg.lean` |
| 28 | `nilpotent_2x2_iff` | proved | `NilpotentMatricesPrescribedDiagonalCount/FineHerstein.lean` |
| 29 | `prescribed_diag_literal_formula` | proved | `NilpotentMatricesPrescribedDiagonalCount/Consequences.lean` |
| 30 | `no_zeroSumPartition_of_trace_ne_zero` | proved | `NilpotentMatricesPrescribedDiagonalCount/Consequences.lean` |
| 31 | `treeInversionPoly_values` | proved | `NilpotentMatricesPrescribedDiagonalCount/Consequences.lean` |
| 32 | `prescribedDiagPoly_natDegree_leadingCoeff` | proved | `NilpotentMatricesPrescribedDiagonalCount/Consequences.lean` |
| 33 | `prescribedDiagPoly_next_coeff` | proved | `NilpotentMatricesPrescribedDiagonalCount/PolyInvariants.lean` |
| 34 | `prescribedDiagPoly_order_at_one` | proved | `NilpotentMatricesPrescribedDiagonalCount/OrderAtOne.lean` |
| 35 | `generic_diag_formula_connGraph` | proved | `NilpotentMatricesPrescribedDiagonalCount/Consequences.lean` |
| 36 | `torusConj_preserves` | proved | `NilpotentMatricesPrescribedDiagonalCount/Torus.lean` |
| 37 | `generic_diag_torus_free` | proved | `NilpotentMatricesPrescribedDiagonalCount/Torus.lean` |
| 38 | `generic_diag_torus_orbit_count` | proved | `NilpotentMatricesPrescribedDiagonalCount/Torus.lean` |
| 39 | `prescribed_diag_partition_invariance` | proved | `NilpotentMatricesPrescribedDiagonalCount/Consequences.lean` |
| 40 | `prescribed_diag_perm_invariance` | proved | `NilpotentMatricesPrescribedDiagonalCount/Consequences.lean` |
| 41 | `prescribed_diag_smul_invariance` | proved | `NilpotentMatricesPrescribedDiagonalCount/Consequences.lean` |
| 42 | `prescribed_diag_strict_mono` | proved | `NilpotentMatricesPrescribedDiagonalCount/Consequences.lean` |
| 43 | `prescribed_diag_ge_generic` | proved | `NilpotentMatricesPrescribedDiagonalCount/Consequences.lean` |
| 44 | `nilpotentIdeal_zeros` | proved | `NilpotentMatricesPrescribedDiagonalCount/ZeroLocus.lean` |
| 45 | `nilpotentCoordRing_geometrically_integral` | proved | `NilpotentMatricesPrescribedDiagonalCount/Irreducible.lean` |
| 46 | `nilpotentCoordRing_dimension` | proved | `NilpotentMatricesPrescribedDiagonalCount/Dimension.lean` |
| 47 | `nilpotentCoordRing_smoothLocus` | proved | `NilpotentMatricesPrescribedDiagonalCount/SmoothLocus.lean` |
| 48 | `two_by_two_zero_diag_two_lines` | proved | `NilpotentMatricesPrescribedDiagonalCount/TwoByTwo.lean` |
| 49 | `two_by_two_nonzero_diag` | proved | `NilpotentMatricesPrescribedDiagonalCount/TwoByTwo.lean` |
