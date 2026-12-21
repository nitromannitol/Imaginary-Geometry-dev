# Node 26.1 (`IGBlueprint.n26_1`) — Board-Only Outage Proof Plan

- **Owner**: `igc-n4` (reserved in `board2/n4/STATUS.md` `2026-12-21 10:08 UTC`; verified zero overlap across all worker boards).
- **Target Frozen Statement**: `IGBlueprint.n26_1` in `IGBlueprint/S26Inverse.lean:14-24` (219 open descendants — highest-descendant unreserved open node in `dependency-review.tsv`).
- **Sole Open Declared Upstream Input**: `IGBlueprint.n22_1` (`IGBlueprint/S22.lean`).
  - Explicit named premise used in all conditional `N26_1*` modules:
    ```lean
    def ExitUniquePremise (p : Seed) (U : Window) (m : ℂ → ℝ) : Prop :=
      ∀ V, exitWindow V U → ∃! J' : Measure (ExitPair U), ExitPrescription p m V J'
    ```
  - Exact discharge once `n22_1` is published:
    `fun V hV => ((n22_1 p U m hp hu).1 V hV).1`.
- **Import-Closure Safety**:
  - `IGBlueprint/S26Inverse.lean` imports `IGBlueprint.Capacity` and `IGBlueprint.S24Coordinate`.
  - None of `N26_1*.lean` imports `IGBlueprint.S26Inverse` or `IGBlueprint.S22`.
  - Every `IGBlueprint.Lib.*` dependency used (`N22_1*`, `N30_2*`, `N39_1`, `N23_1PrefixCharts`, `N21_3*`, `KoebeChartUnique`, `N25_2*`, `LQGMetric.MQ.ZBCM`, `InteractingSLE.Spec.Exist.Uniq`) is already strict and acyclic with respect to `S26Inverse`.

## Module Architecture (`board2/n4/downstream-26_1/`)

1. **`N26_1Capacity.lean`** (zero `n22_1` premise; pure Dirichlet Hilbert space & capacity)
   - `plateau_mem_zeroSpace`, `cmTestOn_eq_negLap`, `asTest_negLap_eq_cmTestOn`
   - `plateProj_apply`: `plateProj U K g φ = greenCov (points U \ K) (negLap g) φ` via `N30_2EnergyDistribution.ambientCovDist`
   - `plateU_indep_plateau`: `plateU U K g₁ = plateU U K g₂` for any two plateaus of `K` in `U` (via `N22_1.ambient_green_laplacian`)
   - `plateU_negLap_eq_plateQ`: `plateU U K g (asTest U (negLap g)) = plateQ U K g`
   - `plateQ_eq_capacity`: `plateQ U K g = capacity U K` via orthogonal projection of `gradLin U g_zs` onto `range (inclEnergy hAU)` in `gradClosure U (zeroSpace U)`
   - `capacity_mono`: `K₁ ⊆ K₂ → capacity U K₁ ≤ capacity U K₂`
   - `capacity_pos_of_geometricTo`: `0 < capacity U (e.trace s)` whenever `Greenian U`, `0 ∈ points U`, `e.geometricTo s`, `e.trace s ⊆ points U` (via `N22_1.capacity_le_log_radius` + IVT + `N39_1.annulus_poincare` + `inner_zbRiesz_gradFeat` + `L^2` Cauchy–Schwarz)

2. **`N26_1GeometricRead.lean`** (geometric exit reading & `readSigma` equality)
   - `flow_seed_params`: `Seed.flow k 0 0` has `good`, `q = k`, `ρ = 2 - k`, `b = 0`, `r = period k > 0` for `flowing k`
   - `exitJoint_passive_ae`: from `ExitUniquePremise` + `N22_1.exists_absolute_exit` + `N22_1.forward_absolute_exit_graph_ac`, `J.map Prod.fst ≪ S.map Prod.fst` hence `∀ᵐ x ∂J, x.1.passiveTo (x.1.exitTime V)` for all `0 < k < 4`
   - `geometricExit_to_exitStop`: `GeometricExit V J τ → exitStop V J τ`
   - `reciprocalDisk_time_unique`: `0 ∈ K → reciprocalDisk K s₁ f₁ → reciprocalDisk K s₂ f₂ → s₁ = s₂` via `N74_1Scale.exists_transition` + Schwarz
   - `prefixTo_finiteTrace_eq`: `(e.prefixTo T).finiteTrace = e.trace T` for `e.geometricTo T`
   - `prefixTo_inj_noLift`: `e₁.prefixTo s₁ = e₂.prefixTo s₂ → s₁ = s₂ ∧ e₁.noLift s₁ = e₂.noLift s₂` (via `reciprocalDisk_time_unique`, `eq_of_reciprocalDisk`, radial Loewner derivative at `r = 0`, continuity of `U`, `N22_1.passive_separator_unique_to`)
   - `recovers_noLift_of_prefix`: Borel left inverse `decodePrefix : Curve → ℝ × PlaneRay` via `exists_measurable_superset_of_null` + Lusin–Suslin (`InteractingSLE.Exist.exists_measurable_leftInverse_of_injOn`)
   - `readSigma_prefix_index_eq`: `readSigma J (fun x => (x.1.prefixTo (τ x.1), x.1.index (τ x.1))) = readSigma J (fun x => (τ x.1, x.1.absolute (τ x.1)))`

3. **`N26_1ShiftInvariance.lean`** (Cameron–Martin plateau shift = `J' = J`)
   - `addIndex_mean`, `addIndex_hasBanks`, `addIndex_grounded`: shifting `e` by `addIndex j` shifts `e.mean p s` by `+ j * p.r` and shifts grounded `M` by `+ (j * p.r) • plateU U (e.trace s) g`
   - `plateY`, `plateDensity`: `Y h = (h - regular U m) (asTest U (negLap g))`, `L t h = exp (t * Y h - t^2 * energy U g / 2)`
   - `gff_tilt_shift_marginal`: tilting `gffLaw U m` by `L t` and subtracting `regular U (t • g)` preserves `gffLaw U m` (via `LQGMetric.MQ.map_tiltMeasure_cmSigma`)
   - `cond_zb_tilt_formula`: tilting `ν.map (· + M)` (where `ν` is `IsZBGFFExtOn (U \ K) U`) by `L t` yields total mass `exp (t * plateB m g M - t^2 * plateQ U K g / 2)` and normalized law `ν.map (· + M + t • plateProj U K g)`
   - `exitPrescription_shift_tilt`: `J' := (J.withDensity (ENNReal.ofReal ∘ L p.r ∘ Prod.snd)).map (fun x => (x.1.addIndex (-1), x.2 - regular U (p.r • g)))` satisfies `ExitPrescription p m V J'`
   - `shift_tilt_eq`: by `ExitUniquePremise`, `J' = J`

4. **`N26_1Posterior.lean`** (Clause 1: `BankPosterior J τ (period k) m g`)
   - From `J' = J`, `GeometricExit` is `addIndex (-1)`-invariant `J`-a.e., `Z` is invariant, `N` shifts by `-1`, `M` shifts by `-r • plateU U z.finiteTrace g`
   - Disintegrate `(Z, (N, M))` via `condDistrib`
   - Prove exact discrete Gaussian recurrence `p_{k-1} = p_k * exp (r * plateB m g M_k - r^2 * c / 2)` and `M_{k+1} = M_k + r • u`, telescope to `discreteGaussian r (plateB m g M_i) c`, prove strict positivity for all `j : ℤ`, `HasLawOn` of `discreteLaw`, and assemble `BankPosterior J τ (period k) m g`

5. **`N26_1ModeRecovery.lean`** (Clause 2: half-period affinity + least mode + consistency transport + Borel–Cantelli)
   - `exitTime_geometricExit`: `GeometricExit (V i) J_i (fun e => e.exitTime (V i))`
   - `half_period_affinity`: `1 = ∫ z, exp (r^2 * c(z) / 8) * ∑' k : ℤ, √(p_k(z) * p_{k-1}(z))` via `L_{r/2}`
   - `leastMode`, `measurable_leastMode`, `discreteLaw_unimodal_error`: `1 - p_{k̂} ≤ ∑' k, √(p_k * p_{k-1})`
   - `mode_error_tail_bound`: `P(k̂_n(Z_n) ≠ N_n ∧ capacity U (Z_n).finiteTrace ≥ C) ≤ exp (-r^2 * C / 8)`
   - `winding_diff_from_prefix`: `N_i = N_n + Δ(n, i)(Z_n)` `J`-a.e. for `i ≤ n` via `Ray.consistent` + `decodePrefix`
   - `recovers_indices_on_divergent`: deterministic subsequence `N_m` with `J {y ∈ E | c_{N_m} < m} ≤ 2^{-m}`, Borel–Cantelli, discrete `limUnder` estimator proving `Recovers (J.restrict {y | divergent U (Z y)}) Z (fun y i => (y.1 i).index ((y.1 i).exitTime (V i)))`

6. **`N26_1Root.lean` + `S26Inverse_n26_1.patch.md` + `probe_n26_1.lean`**
   - `n26_1_of_exitUnique`: combines Clauses 1 and 2 under `ExitUniquePremise (Seed.flow k 0 0) U m`, matching `IGBlueprint.n26_1` conclusion term-for-term.
   - `S26Inverse_n26_1.patch.md`: additive 1-import + 1-line proof body patch for `IGBlueprint/S26Inverse.lean` once `n22_1` is published.
   - `probe_n26_1.lean`: Lib-level verification harness checking exact signature match + `#print axioms`.
