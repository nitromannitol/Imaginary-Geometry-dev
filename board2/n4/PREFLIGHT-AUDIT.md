# Board-only pre-flight static audit of `N24_1*` (staged while `task-1292` waits in LQ)

**NOTE**: No edits have been made to `neon4/lean/` while `task-1292` is queued/admitted. Apply these exact fixes together with any elaboration diagnostics reported by `task-1292` at the next safe idle boundary.

## Per-file transitive closure audit (all 15 `N24_1*.lean` modules across `IGBlueprint/` and `ig/`)
Only 4 distinct symbols were outside the per-file transitive import closure (all target modules verified `S24Window`-free):

1. `IGBlueprint/Lib/N24_1Tilt.lean`:
   - Line 559, 561, 563: `N4_1.integrable_mul_test_locW` -> add `import IGBlueprint.Lib.N4_1Corr` (`S24Window`-free).
   - Line 1129: `N22_1.map_withDensity_read` -> add `import IGBlueprint.Lib.N22_1TiltMarginal` (`S24Window`-free).
   - Line 1298: `N4_1.map_eq_gffLaw'` -> add `import IGBlueprint.Lib.N4_1Mk` (`S24Window`-free).
2. `IGBlueprint/Lib/N24_1ProjApprox.lean`:
   - Line 1905: `N4_1.integrable_mul_test_locW` -> add `import IGBlueprint.Lib.N4_1Corr` (`S24Window`-free).
   - Lines 677, 690, 1893, 1916: `N2_2Integrand.dirTest_apply` -> replace with `dirTest_apply` (from `N24_1DiskSurvival`, or `N4_1.dirTest_apply'` from `N4_1Ind`).
3. `IGBlueprint/Lib/N24_1SurvivorCond.lean`:
   - Lines 867, 871, 1200, 1205, 1386, 1387: `N4_1.integrable_mul_test_locW` -> automatically satisfied once `N24_1Tilt` and `N24_1ProjApprox` import `N4_1Corr`.

All other qualified `IGBlueprint.*` and `ig/` (`InteractingSLE.*`, `QuantumZipper.*`, `LQGMetric.*`, `SmallGammaGeodesics.*`, `SupercriticalConformalCovariance.*`) references across all 15 `N24_1*.lean` modules were verified present in each file's exact transitive import closure.

## Additional Mathlib / API audit (staged board-only at 04:45 UTC)
5. Export `sum_get_eq_list_sum`, `cot_neg_local`, `cot_sub_pi_local` (currently `private`) from `N24_1OpeningGeom.lean` so downstream modules can reuse them:
   - `N24_1TargetDiff.lean`: lines 669, 685 (`List.sum_eq_sum_get` -> `sum_get_eq_list_sum`), line 704 (`Real.cot_sub_pi` -> `cot_sub_pi_local`).
   - `N24_1SurvivorMean.lean`: lines 1253, 1606 (`Real.cot_neg` -> `cot_neg_local`), lines 1298, 1394, 1629, 1711, 1876, 1915 (`Real.cot_sub_pi` -> `cot_sub_pi_local`).
6. `continuous_iff_continuousOn_univ` -> `continuousOn_univ.1`:
   - `N24_1MeasurableCut.lean`: lines 92, 437.
   - `N24_1Tilt.lean`: line 936.
7. `zero_le _` (implicit argument in Mathlib) -> `zero_le` or `bot_le` (36 hits, mostly `N24_1Assembly.lean`).
8. `N2_2Integrand.covVec_smul` -> `(N2_2Integrand.covL ...).map_smul ...` (3 hits: `N24_1Assembly.lean:132,143`, `N24_1ChordalMart.lean:1758`).
9. Optional lint cleanup: `push_neg` -> `push Not` (68 hits).
10. `N24_1Assembly.lean:245`: `opening_exit_norm hv hval hlife hWc hW0` -> `opening_exit_norm hR hz hval hlife hWc hW0`.
