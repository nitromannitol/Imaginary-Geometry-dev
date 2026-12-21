# Second Pre-Flight Static Audit (`N24_1*` Batch 2–6, read-only while `task-1601` waits)

Recorded at `2026-12-21 06:21 UTC` strictly board-only (zero edits to `neon4/lean/` while `task-1601` is queued).

## Confirmed Identifier Fixes Ready for Safe Idle (if `task-1601` hits them)

1. **`N2_2Integrand.covVec` → `QuantumZipper.Thm11Asm.covVec` & `N2_2Integrand.gradFeat` → `QuantumZipper.K3.gradFeat`**
   - `N24_1Tilt.lean`: lines 242–259, 1818, 1864–1865
   - `N24_1ChordalMart.lean`: line 1756
   - `N24_1Assembly.lean`: lines 132–133, 145–146
2. **`N6_1.isForcePath_rightImg` → `InteractingSLE.MartChar.isForcePath_rightImg`**
   - `N24_1ChordalMart.lean`: line 1480
   - `N24_1Assembly.lean`: lines 775, 1003, 1060, 1205
3. **`QuantumZipper.RS.fwdMapInv_notMem_fwdHull` → `(QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull ...).2`**
   - `N24_1HarmonicDiff.lean`: line 212
   - `N24_1ProjApprox.lean`: line 1068
4. **`LQGMetric.eq_of_map_distEval` → inline 4-line cylinder-σ-algebra `ext` proof (as in `LQGMetric/Field/ZeroBoundaryLaw.lean:158-163`)**
   - `N24_1Tilt.lean`: line 1245
5. **`LQGMetric.TestOn.coe_mk` / `coe_add` / `coe_sub` / `coe_smul` → `TestFunction.add_apply` / `sub_apply` / `smul_apply` / `rfl`**
   - `N24_1Tilt.lean`: line 179
   - `N24_1ProjApprox.lean`: lines 1624, 1832, 1863
   - `N24_1ChordalMart.lean`: lines 1234, 1257, 1260

Note: Because `N24_1Tilt.lean` and `N24_1ProjApprox.lean` are N4-owned shared sources reconciled with W1 (`LEAD-TILT-FACTOR-REVIEW.md`), any elaboration repairs applied at safe idle will preserve the exact Lead-accepted general + old-wrapper declarations and report the exact updated SHA256s for W1 synchronization.


## Additional Static Catches from W1 (`W1-CLOCK-NOTE.md`, `06:27–06:34Z`)

6. **`N24_1ChordalMart.lean` lines 1586–1592 & 1805–1811 (`hdrv_eq` / `hZp_eq`)**:
   - Replace the bogus global `Real.tan` rewrite with `WinDet.zc_eq_of_inside` on `v = max 0 (min (o.time x.1 : ℝ) (invClock u (o.time x.1 : ℝ) t)) ∈ Icc 0 (o.time x.1)` using `opening_inside_time` (exact pattern in `board2/w1/downstream-25/N25_6TubeClockSpec.lean:tube_safe_raw_driver`).
7. **`N24_1ChordalMart.lean` lines 1596–1610 & 1815–1819 (`hwpath_eq` negative-time branches)**:
   - `SW.invClock u T t = t` (not `0`) for `t < 0`. Use `have htneg : invClock ... t = t := by simp [invClock, ht]` + `min_eq_right (ht.le.trans hT)` + `max_eq_left ht.le` (exact pattern in `N25_6TubeClockSpec.lean:tube_wpath`).
8. **`N24_1Assembly.lean` lines 1005–1035 (`hσ_mono`) & 1128–1131 (`hhs`)**:
   - Remove unused `hσ_mono` (the finite prefix supremum `σ'` already provides everywhere monotonicity) and remove unused invalid `hhs` (`hhs'` is the valid proof, or use `InteractingSLE.WFS.hitRule_eq_of_hit_before`).

## Third-Pass Line-by-Line Static Catches (`2026-12-21 07:05–07:12 UTC`)

9. **`Complex.arg_pos_iff` does not exist in Mathlib** (use `lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hwH.le) (fun h => by linarith [(Complex.arg_eq_zero_iff.1 h.symm).2])`):
   - `N24_1ChordalMap.lean`: line 129
   - `N24_1HarmonicDiff.lean`: line 437
   - `N24_1SurvivorMean.lean`: line 381
   - `N24_1ChordalMart.lean`: lines 1659, 1842
10. **`hDS.2.1.2.1` → `hDS.2.1.1`** (`DiskSurvival` has `hDS.2.1 : Coupling J (radial ...) (gffLaw ...)`, whose `.1` is `J.map Prod.fst = radial ...`):
   - `N24_1Tilt.lean`: lines 899, 914 (preserve exact Lead-accepted general + old-wrapper declarations!)
   - `N24_1SurvivorCond.lean`: line 368
   - `N24_1ChordalMart.lean`: lines 290, 823, 915, 979
   - `N24_1Assembly.lean`: line 656
11. **`N2_2Integrand.dirTest_apply` → `dirTest_apply`** (defined in `N24_1DiskSurvival.lean:212`, or `N4_1.dirTest_apply'`):
   - `N24_1Tilt.lean`: lines 178, 181, 195, 1834, 1857, 1887
   - `N24_1SurvivorCond.lean`: lines 519, 612, 674, 803, 933, 1149
   - `N24_1Assembly.lean`: lines 116, 171
12. **`InteractingSLE.GFF.exists_cutoff` tuple order** is `⟨χ, hχ_cd, hχ_cs, hχ_supp, hχ_one⟩` (`tsupport ⊆ U` is 3rd, `EqOn χ 1 K` is 4th):
   - `N24_1ProjApprox.lean`: line 1879
   - `N24_1SurvivorCond.lean`: line 645
   - `N24_1ChordalMart.lean`: line 1221
13. **`N24_1DiskSurvival.lean` line 455**:
   - Remove stray `rw [← hCoup.1] at *` right before `have h1 := ae_life_eq_top_of_legal ...; rw [← hCoup.1, ...]` (it rewrites `hCoup` itself!).
14. **`N24_1SurvivorMean.lean` lines 676–677 & 705**:
   - Remove unused incomplete `have hspec := Classical.epsilon_spec ...` (lines 676–677) and duplicate `rw [hdlift_eq hzU.2.1, ...]` at line 705 (before the actual `rw [hdlift_eq hzU.2.1]` at line 732).
15. **`N24_1SurvivorCond.lean`**:
   - Lines 423–428: remove bogus `have hA_open := QuantumZipper.isOpen_H.inter (hdom_open.preimage ...)` (use `hA_open'` directly).
   - Line 814: remove stray `rw [SupercriticalConformalCovariance.integral_mul_confPushTest ho ψ] at *` inside `have h1 : Integrable ...`.
   - Line 1118: `exists_diffExt hR hz hWc_x hWc0_x hs_nn hstep_x.1 q b` → `exists_diffExt (o.a.strength q) b hR hz hWc_x hWc0_x hs_nn hstep_x.1` (argument order + `o.a.strength q`!).
16. **`N24_1Assembly.lean` + `N24_1ChordalMart.lean` (`hdrv_eq` & `hwpath_eq` duplication)**:
   - Factor ONE clean lemma `drvM_eq_openingChordalDriver` & `wpath_drvM_eq_openingChordalDriver` in `N24_1ChordalMart.lean` (using `WinDet.zc_eq_of_inside` and `invClock ... u = u` for `u < 0`) and reuse in ALL 5 sites (`N24_1ChordalMart.lean:1586, 1805` and `N24_1Assembly.lean:387, 804, 926`).
17. **`opening_mob_maps hR hz` does not exist** (replace with `opening_full_disk o hz_pos` + `opening_inv_f_H` / small helper):
   - `N24_1ChordalMart.lean`: lines 1840, 1844, 1845
   - `N24_1Assembly.lean`: lines 460, 904, 905
18. **`opening_exit_norm hv` → `opening_exit_norm hR hz`**:
   - `N24_1ChordalMart.lean`: lines 1838–1839
   - `N24_1Assembly.lean`: line 662
19. **`N24_1Assembly.lean` additional signature/syntax fixes**:
   - Lines 465–468: delete unused invalid `have hyH : ... := by left; by_contra _; exact absurd rfl (by trivial)`.
   - Line 487: delete stray invalid `refine hinj_y : y = w`.
   - Line 789: `condExp_tiltedField_eq_couplingMean hq hv hDS hEquiv hQ_dir (tauCh o q') hτ_rs hτ_le ψ` → `condExp_tiltedField_eq_couplingMean hq hv hDS hEquiv hτ_rs hτ_le hQ_dir ψ`.
   - Line 909: `exists_readSigma_subset_dom hq hv.1 hDS (tauCh o sR) hτ_rs hfK_comp hfK_sub` → `exists_readSigma_subset_dom hq hv.1.1 hDS hτ_rs hfK_comp hfK_sub`.
   - Line 981: `hB_avoid` uses `ae_of_ae_map` on `h1 : ∀ᵐ p ∂P, ...`; lift via `hP_fst` + `Measure.ae_prod_iff_ae_ae` (since `P = Q.prod P₀` and `P₀` is a probability measure).
   - Line 1437: `N6_3.ofRaw_comp_mono` is actually in scope (via `N24_1ReferenceGraph`), verify on compile.
   - Lines 1442 & 1490: `restrictField_tiltedField_eq_localField hq hv (default, k)` and `restrictField_tiltedField_eq_localField hq hv p.1.1` (takes `x : DiskPair`, not `k : DiskField`).

## Fourth-Pass Full-Namespace Verifier Catches (`2026-12-21 07:10–07:13 UTC`)

20. **`SmallGammaGeodesics.CC.{inverse_conformal,inverse_deriv_mul,confPush_support_image}` → `SupercriticalConformalCovariance.Reversal.{inverse_conformal,inverse_deriv_mul}` & `InteractingSLE.WangWu.tsupport_confPushTest_subset`** (or `N29_1.confPush_support_image`):
    - `N24_1DiskSurvival.lean`: lines 257, 356, 371, 375, 515
    - `N24_1PlaneWindows.lean`: line 1116
21. **`InteractingSLE.zbAdmissible_of_subset_H` → `LQGMetric.zbAdmissible_of_subset_H`**:
    - `N24_1PlaneWindows.lean`: line 1117
22. **`N25_2.restrictField_trans` → `N21_2.restrictField_trans`** (check import `N21_2PullRestrict` in `N24_1ReferenceGraph.lean`):
    - `N24_1ReferenceGraph.lean`: line 571
23. **`N25_2.asTest_apply` → `N4_7.asTest_apply` & `N4_1.restrictField_apply` → `N4_7.restrictField_apply`**:
    - `N24_1Tilt.lean`: lines 525, 543, 551, 573
24. **`QuantumZipper.K3.abs_gradInner_le` → inline Cauchy–Schwarz (or `N26_2.abs_gradInner_le`)**:
    - `N24_1ProjApprox.lean`: line 730
25. **`N21_1Pair.{continuousOn_radialMap2,cis_continuousOn}` → `N21_3.continuousOn_radialMap2` & `IGBlueprint.Lib.cis_continuousOn`**:
    - `N24_1SurvivorMean.lean`: lines 954, 956, 977, 979
26. **`QuantumZipper.FwdHolo.isForwardSol_fwdMap` → `QuantumZipper.FwdClock.isForwardSol_fwdMap` & `QuantumZipper.lamC` → `lam` (or `InteractingSLE.sleLambda`)**:
    - `N24_1SurvivorMean.lean`: lines 613, 1516, 1810
27. **`InteractingSLE.DerivLog.continuousAt_logDerivFwd` → `InteractingSLE.continuousAt_logDerivFwd`**:
    - `N24_1SurvivorMean.lean`: lines 848, 2056
    - `N24_1SurvivorCond.lean`: line 1416
28. **`N20_1T.{measurable_V,measurable_life}` → `N20_1Z.measurable_V` (or `RadTransfer.measurable_V` / `OneUnique.measurable_life`) & `InteractingSLE.WangWu.stronglyAdapted_geom{L,R}` → `InteractingSLE.MartChar.stronglyAdapted_geom{L,R}`**:
    - `N24_1ChordalMart.lean`: lines 288, 565, 566, 567, 930, 942
29. **`N4_1.good_of_generated` → `PathMeasurable.good_of_generated`**:
    - `N24_1Assembly.lean`: lines 1368, 1472, 1497

## Pass 5 Audit (Complete Remaining Line Ranges of `N24_1ProjApprox`, `N24_1Tilt`, `N24_1SurvivorMean`, `N24_1ChordalMart`)
30. **`N24_1ProjApprox.lean:625-628` (`hderiv_k`)**:
    - Unused `have hderiv_k : ∀ z ∈ D_s, HasFDerivWithinAt k ((deriv k z : ℂ →L[ℂ] ℂ).restrictScalars ℝ) D_s z` has invalid type (`deriv k z` is `ℂ`, not `ℂ →L[ℂ] ℂ`). Delete those 4 lines!
31. **`N24_1ProjApprox.lean:637, 1717` (`Complex.det_restrictScalars_smulRight_one`)**:
    - Does NOT exist in Mathlib or `ig/`!
    - Replace both with a 6-line helper `private theorem det_restrictScalars_smulRight_one (a : ℂ) : ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ).det = ‖a‖ ^ 2` via `LinearMap.det_toMatrix Complex.basisOneI` (`Matrix.det_fin_two`, `Complex.normSq_apply`, `Complex.normSq_eq_norm_sq`).
32. **`N24_1SurvivorMean.lean:2058` (`HasDerivAt.of_comp_left`)**:
    - Replace unverified `HasDerivAt.of_comp_left` with a direct 5-line `Complex.log` local identity: since `c := deriv (fwdMap Wc (u t)) z ≠ 0` and `exp (logDerivFwd w - logDerivFwd z) = deriv (fwdMap) w / c` with `logDerivFwd w - logDerivFwd z → 0`, locally `logDerivFwd w = Complex.log (deriv (fwdMap) w / c) + logDerivFwd z`, which is immediately `DifferentiableAt ℂ` via `Complex.differentiableAt_log` (`1 ∈ slitPlane`)!
33. **`N24_1ChordalMart.lean:65, 565` (`N20_1T.measurable_W.eval 0`)**:
    - Verify whether `N20_1T.measurable_W.eval 0` elaborates cleanly; if not, replace with `(measurable_pi_apply 0).comp N20_1T.measurable_W`.
34. **`N24_1Tilt.lean:170, 1327` (`InteractingSLE.lapTest`)**:
    - `lapTest` lives in `InteractingSLE.LocalSets`, NOT `InteractingSLE`! Replace `InteractingSLE.lapTest` → `InteractingSLE.LocalSets.lapTest` (note: also check line 1327 `InteractingSLE.LocalSets.coe_lapTest` or `simp [MarkovHarm.cmTestOn_apply, InteractingSLE.LocalSets.lapTest, ...]`).
35. **`N24_1SurvivorCond.lean:385, 617, 818, 1174` (`SupercriticalConformalCovariance.integral_mul_confPushTest`)**:
    - `integral_mul_confPushTest` lives in `SupercriticalConformalCovariance.ZBConformal`! Replace `SupercriticalConformalCovariance.integral_mul_confPushTest` → `SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest` (or `integral_mul_confPushTest` since `ZBConformal` is open).



## Additional Mathlib-Name Audit Fixes (#36–#47) Verified Directly Against `.lake/packages/mathlib/Mathlib/`

36. **`N24_1ProjApprox.lean:226, 362, 367, 370, 1585, 1645, 1679`**:
    - `Complex.volume_preserving_equivRealProd` → `Complex.volume_preserving_equiv_real_prod`
    - `Complex.equivRealProd.toHomeomorph.measurableEmbedding` → `Complex.measurableEquivRealProd.measurableEmbedding`
    - `Complex.equivRealProd_apply` → `Complex.measurableEquivRealProd_apply`
37. **`N24_1TargetDiff.lean:440` & `N24_1SurvivorMean.lean:1224, 1579`**:
    - `N24_1TargetDiff.lean:440`: `Complex.arg_of_re_pos hre` does not exist; replace using `Complex.tan_arg` + `Real.arctan_tan` + `Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)`:
      ```lean
      have harg := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
      have htan := Complex.tan_arg (-I * ((u : ℂ) - star o.z))
      rw [← Real.arctan_tan harg.1 harg.2, htan, h1]
      ```
    - `N24_1SurvivorMean.lean:1224, 1579`: `Complex.arg_mem_Ioo_of_re_pos hre` → `abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))`.
38. **`N24_1SurvivorMean.lean:699`**: `Complex.exp_mul_nat` → `Complex.exp_nat_mul` (commute factors first).
39. **`N24_1HarmonicDiff.lean:473, 499, 726, 727`**: `Complex.isLocalConstant_of_exp_eq_one` does not exist in Mathlib. Add a 15-line `private theorem eqOn_of_exp_eqOn_preconnected` (exact discrete-value `IsPreconnected` proof via `Complex.exp_eq_one_iff` + `2π` ball separation) and use it at lines 473, 499, 726, 727.
40. **`N24_1HarmonicDiff.lean:1059`**: `ContinuousLinearMap.opNorm_smulRight_one_eq _` does not exist. Replace with 4-line `le_antisymm` using `ContinuousLinearMap.opNorm_le_bound` and `ContinuousLinearMap.le_opNorm ... (1 : ℂ)`.
41. **`N24_1SurvivorCond.lean:992`**: `ENNReal.tsum_ofReal_ne_top_iff` does not exist. Replace with:
    ```lean
    have hsum_x : Summable (fun n : ℕ => ‖f_lim x - f_n n x‖ ^ 2) := by
      have h := ENNReal.tsum_coe_ne_top_iff_summable_coe.1 hx.ne
      simpa only [Real.coe_toNNReal', max_eq_left (sq_nonneg _)] using h
    ```
42. **`N24_1ProjApprox.lean:1093`**: `Filter.eventually_cobounded` does not exist. Replace `hcb.eventually (Filter.eventually_cobounded.2 ⟨6 * R_inf, fun z hz => hz⟩)` with `hcb.eventually (Filter.eventually_cobounded_le_norm (6 * R_inf + 1))` (or `Filter.hasBasis_cobounded_norm`).
43. **`N24_1Tilt.lean:189, 191` & `N24_1Assembly.lean:131, 144, 172`**:
    - `InnerProductSpace.laplacian_const_smul` → `InnerProductSpace.laplacian_smul`
    - `InnerProductSpace.laplacian_finset_sum` does not exist; prove via 3-line `Finset.induction` using `InnerProductSpace.laplacian_add` and `InnerProductSpace.laplacian_const` (zero).
44. **`N24_1Assembly.lean:1281`**: `Measure.compProd_fst` → `Measure.fst_compProd`.
45. **`N24_1ProjApprox.lean:740` & `N24_1Tilt.lean:1520`**: `Real.integral_mul_le_L2_norm_mul_L2_norm` does not exist. Replace with `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two` (with `Real.rpow_two` and `Real.sqrt_eq_rpow`).
46. **`N24_1PlaneWindows.lean:665`**: `Measurable.tsum hA` → `Measurable.ennreal_tsum hA`.
47. **`N24_1HarmonicDiff.lean:773` (and any second ray-limit occurrence)**: `Complex.tendsto_ofReal_atTop_cobounded` → `RCLike.tendsto_ofReal_atTop_cobounded ℂ`.

## Additional Namespace & Mathlib-Lemma Audit Fixes (#48–#57) Verified Directly Against `.lake/packages/mathlib/Mathlib/`

48. **`N24_1HarmonicDiff.lean:753, 817, 818, 838, ...`**: `Complex.continuousAt_log` → `Complex.continuousAt_clog` (all occurrences in `N24_1HarmonicDiff.lean`). Also `:783, 865`: `Complex.tendsto_ofReal_atTop_cobounded` → `RCLike.tendsto_ofReal_atTop_cobounded ℂ`.
49. **`N24_1ChordalMart.lean:1297`**: `Complex.mul_comm` → `mul_comm`.
50. **`N24_1Tilt.lean:1190`**: `Measure.ext_of_forall_integral_eq_of_IsFiniteMeasure` → `MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure`.
51. **`N24_1Tilt.lean:1221`**: `Measure.ext_of_generate_finite` → `MeasureTheory.ext_of_generate_finite`.
52. **`N24_1Tilt.lean:50, 1094, 1250`**: `Measure.isProbabilityMeasure_map ...` → `inferInstance` (or `Measure.isProbabilityMeasure_map_iff` — `MeasureTheory/Measure/Typeclasses/Probability.lean:124` already provides the global instance `IsProbabilityMeasure (map f μ)`).
53. **`N24_1Assembly.lean:1499, 1502, 1506`**: `Measure.map_map_of_aemeasurable` → `AEMeasurable.map_map_of_aemeasurable`.
54. **`N24_1Tilt.lean:1684`**: `Measure.restrict_withDensity` → `MeasureTheory.restrict_withDensity`.
55. **`N24_1Tilt.lean:1360`**: `Metric.cauchySeq_iff_tendsto_dist_atTop_0` → `cauchySeq_iff_tendsto_dist_atTop_0`.
56. **`N24_1ChordalMart.lean:512, 1110`**: `Metric.eventually_nhdsWithin_iff.1 ...` → `Metric.mem_nhdsWithin_iff.1 ...` (and apply `hδb ⟨hdist, hmem⟩`).
57. **`N24_1ChordalMart.lean:1554`**: `ProbabilityTheory.integrable_id_gaussianReal` → `(ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl`.

## Additional Deep Snake-Case Audit Fixes (#58–#69) Verified Directly Against Mathlib / `ig/` / `IGBlueprint/`

58. **`N24_1Tilt.lean:1961` & `N24_1SurvivorCond.lean:424, 1371`**: `condExp_const_mul` → `condExp_smul` (with `smul_eq_mul`).
59. **`N24_1Tilt.lean:541, 548`**:
    - `:541`: `confPushTest_apply_mul` does not exist; use `SmallGammaGeodesics.CC.confPullFun` directly with `invFunOn o.f hWin =ᶠ[𝓝 (o.f z)] o.inv`.
    - `:548`: `confPushTest_tsupport_subset` → `InteractingSLE.WangWu.tsupport_confPushTest_subset`.
60. **`N24_1Tilt.lean:1585`**: `distPullback_symm_self` does not exist; prove inline in 6 lines (`ext ψ; simp [distPullback_apply]` + `confPushTest` inverse cancellation).
61. **`N24_1Tilt.lean:1010, 1595`**: `Radial.dom_subset_D` → `RadSew.radialDomain_subset_D`.
62. **`N24_1Tilt.lean:1901`**: `tsupport_const_smul_of_ne_zero` does not exist; replace with 3-line `Subset.antisymm` via `tsupport_smul_subset_right` for `cE⁻¹ • η` and `cE • (cE⁻¹ • η) = η`.
63. **`N24_1SurvivorMean.lean:438, 870`**: `continuousWithinAt_discrete_iff` does not exist; replace with `continuousWithinAt_const.congr_of_eventuallyEq hev_eq rfl`.
64. **`N24_1ChordalMart.lean:793`**: `measurable_cons` does not exist; `f_cut` is `N21_1Pair.paramWord o.a.data.length ∘ fun z => (z.1, fun i => (z.2 i, o.a.ρ i, o.a.turns i))`, so use `N21_1Pair.measurable_paramWord o.a.data.length` (2 lines).
65. **`N24_1TargetDiff.lean:461`**: `differentiable_iff_hasDerivAt.2 (fun u => ⟨_, hθ_deriv u⟩) |>.continuous` → `continuous_iff_continuousAt.2 fun u => (hθ_deriv u).continuousAt`.
66. **`N24_1SurvivorCond.lean:1286`**: `integral_norm_condExp_le_integral_norm` does not exist; replace with `(integral_mono_ae integrable_condExp.norm integrable_condExp (norm_condExp_le _)).trans (integral_condExp _).le`.
67. **`N24_1PlaneWindows.lean:483`**: `tendsto_finsetSum` → `tendsto_finset_sum`.
68. **`N24_1ChordalMart.lean:113` & `N24_1SurvivorMean.lean:901`**: `continuousOn_Cp` does not exist by that name; prove/use exact continuity of `Cp` from `WinDet` / `N29_1OpeningBase` (`intervalIntegral.continuousOn_primitive_interval`).
69. **`N24_1Tilt.lean` (shared three-file factoring owner check)**: Remember N4 owns `N24_1TargetDiff.lean`, `N24_1ProjApprox.lean`, `N24_1Tilt.lean`; fixes #36, #37, #42, #43, #45, #50, #51, #52, #54, #55, #58, #59, #60, #61, #62, #65 touch those 3 files while preserving 100% of Lead-accepted general + old-wrapper declarations. Record updated SHA256s in `STATUS.md` for W1 sync after safe-idle apply + verification!
70. **`N24_1ChordalMart.lean:776, 972`**: `ENNReal.measurable_coe` → `ENNReal.continuous_coe.measurable`; `NNReal.measurable_coe` → `NNReal.continuous_coe.measurable`.
71. **`N24_1SurvivorMean.lean:799, 802, 825, 828, 844, 922, 926, 943`**: `Complex.continuousAt_log` → `Complex.continuousAt_clog` (same as #48 in `N24_1HarmonicDiff.lean`). Also clean dead prefix `|> fun _ =>` at `N24_1DiskSurvival.lean:395`.
