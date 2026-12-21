# Node 24.2 (`IGBlueprint.n24_2`) — Board-Only Proof Architecture (COMPLETE DRAFT)

**Target theorem** (frozen in `IGBlueprint/S24Window.lean`, 171 open descendants, sole open ancestor `n24_1`):
```lean
theorem n24_2 (q b C : ℝ) (a : CircleWord) (hq : 0 < q) (ha : a.legal)
    (J : Measure DiskPair) (hJ : DiskSurvival q b C a J) :
    Recovers J Prod.snd Prod.fst ∧ J = diskK q b C a
```

All 7 board-only modules are drafted in `board2/n4/downstream-24_2/` with **zero `sorry`s** and **zero edits to `neon4/lean/`**:

1. **`N24_2CanonOpening.lean`**:
   - Pigeonhole selection `canonOpening a` (`z = k + I`, `k ≤ a.data.length`, `R = 1/16`, `x ∉ marks`), proved valid (`canonOpening_valid`).
   - Uniform tip displacement lower bound `norm_sub_cis_ge_of_canonExit` depending only on `a.data.length`.
   - Deterministic divergence `tendsto_iterTime_atTop` via `N29_1.norm_radialInv_sub_le`.
2. **`N24_2StepDecode.lean`**:
   - Universal reference curve recovery `exists_universal_cut_graph` from explicit `DiskGraphPremise q b C` (`n24_1.2`).
   - Closed-form chart value & derivative at `o.z` (`opening_chart_at_target`, `opening_chart_deriv_at_target`).
   - Deterministic curve-to-driver injectivity `opening_radial_eq_of_cut_eq` (via `N4_1.finite_stage_path_of_clock`, `N4_1.directed_life_eta_eq_of_path_eq`, `N4_1Stage.driverOf_eq`, `InteractingSLE.fwdMap_eq_of_eqOn`, `WinDet.zc_eq_of_inside`, `StrictAntiOn Real.cot (Ioo 0 π)`, and `N21_1Pair.radial_force_eq_of_driver_eq`).
   - Lusin–Souslin universal one-step Borel decoder `exists_universal_step_decoder` on `ℝ≥0 × RadialCode` via `cutM o (decodeRadial q.2)`.
3. **`N24_2ProjTest.lean`**:
   - Cayley transport of `dirPair`, `dirTest`, harmonic annihilation `regular dWin m (dirTest v) = 0`, and disk `setIntegral_cis_eq_disk` + `condExp_projection_of_setIntegral_cis`.
   - Continuous linear `dirTestBoxCLM` and continuity/bilinearity of `dirPair D` on `𝓓^{⊤}_{K}(ℂ, ℝ)`.
   - Structural-induction Gram-Schmidt orthonormalization `gramSchmidtBox` on `𝓓^{⊤}_{K}(ℂ, ℝ)` preserving compact support in `K`.
   - Exact conformal rechart invariance `rechart_coefficients_eq`, `rechart_remainder_eq`, `rechart_eq_of_eqOn_Iic`, and pointwise Borel code `rechartPullTestCode`.
4. **`N24_2RestartInvariance.lean`**:
   - Legality persistence `atCut_legal_of_coincident`.
   - Dyadic upper stopping approximation `dyadicUpper` + `recordStop_dyadicUpper`.
   - Compact exhaustion `eventually_subset_dom_of_tendsto_ge`, survivor-mean continuity `tendsto_against_survivorMean_of_tendsto`, and 5-line Green-covariance continuity `tendsto_greenCov_dom_of_tendsto_ge` via `N21_1Pair.radial_survivor_variance`.
   - Exact logarithmic & survivor-mean sewing `logRatio_sew`, `logDeriv_sew`, `survivorMean_rechart_sew`, regular conditional kernel `exists_restartKernel`, countable-rational upgrade `diskSurvival_of_rat` (BOTH `ProjectionTest` and conditional characteristic functions), and direct disintegration of `hJ.2.2.2 (τ + r).1` & `.2` in `exists_restartInvariance`.
5. **`N24_2Assembly.lean`**:
   - `RadialCode`-based `glueRadial` / `measurable_glueRadial` / `glueRadial_eq`.
   - Jointly measurable step pasting `pasteAngle` / `pasteRadialCode` / `decodeRadial_pasteRadialCode_agree`.
   - Jointly Borel step decoder upgrade `exists_jointly_measurable_universal_decoder` via `N2_3Graph.exists_uniform_graph` on `diskK q b C` + field-marginal transfer to all `DiskSurvival q b C a' J`.
   - 4-line deduction `n24_2_of_universal_graph`.
6. **`N24_2RechartAndIter.lean`**:
   - Joint measurability of `canonPoleIdx`, `canonInv`, `canonTimeM`, and `atCut` via `N21_1Pair.measurable_word_of_fixedLength`.
   - Jointly measurable `rechart` reader `exists_jointly_measurable_rechart_read` on `(PCode × ℝ≥0) × DiskField → DiskField`.
7. **`N24_2Root.lean`**:
   - Exact cocycle identities `atCut_add`, `radialInv_add`, `logRatio_radialInv_add`, `logDeriv_radialInv_add`, `rechart_sew`.
   - Complete `Nat.rec` iterative decoder and end-to-end theorem `n24_2_of_diskGraph` matching frozen `IGBlueprint.n24_2`.
