# Node 26.3 (`IGBlueprint.n26_3`) Board-Only Proof Plan

- **Target theorem**: `IGBlueprint.n26_3` in `IGBlueprint/S26Inverse.lean` (197 open descendants; sole open declared input `26.1` in `dependency-review.tsv`, which transitively depends on `22.1`).
- **Reservation**: Formally reserved by `igc-n4` in `board2/n4/STATUS.md` (`2026-12-21 10:48 UTC`), zero overlap across all worker boards.
- **Stage**: Strictly board-only in `board2/n4/downstream-26_3/`; zero edits to `neon4/lean/` while primary 24.1 LQ job is queued/running.

## Exact Frozen Statement (`IGBlueprint/S26Inverse.lean:28-37`)
```lean
theorem n26_3 {Ω : Type} [MeasurableSpace Ω] (b : Background) (k : ℝ)
    (P : Measure Ω) (z : ℕ → ℂ) (θ : ℝ) (h : Ω → Fld b.U) (γ : Ω → ℕ → Ray)
    (hd : denseList b.U z) (hs : SameField b k P z (fun _ => θ) h γ) :
    let Z := fun x => geometries b.U z (γ x)
    let large := ∀ᵐ x ∂P, ∀ i, divergent b.U (Z x i)
    (b.U = ⊤ ∨ large → Recovers P Z h) ∧
    (b.U ≠ ⊤ → ((scDomain b.U → thickBoundary b.U) ∧
      (thickBoundary b.U → large)))
```

## Explicit Upstream Premises & Acyclicity
To keep `IGBlueprint/Lib/N26_3*.lean` 100% acyclic (strictly excluding `IGBlueprint.S26Inverse` and `IGBlueprint.S22`), all open upstream inputs are passed as explicit premises:
1. **`ProperExitPremise (p : Seed) (U : Window) (m : ℂ → ℝ)`** (from `n22_1`):
   - `Exhausts U (exhauster U)` (`∃ V, Exhausts U V`)
   - `Maximal p U m (exhauster U) (maximal p U m)` (`∃ J, Maximal p U m (exhauster U) J`)
   - `∀ V, exitWindow V U → ExitPrescription p m V (exitJoint p m V U)`
2. **`IndicesRecoverPremise (k : ℝ) (U : Window) (m : ℂ → ℝ)`** (from `n26_1` Clause 2):
   - `∀ V, Exhausts U V → ∀ J, Maximal (Seed.flow k 0 0) U m V J → Recovers (J.restrict {y | divergent U (Z y)}) Z (fun y i => (y.1 i).index ((y.1 i).exitTime (V i)))`

Note:
- The whole-plane reconstruction (`b.U = ⊤ → Recovers P Z h`) and `b.U ≠ ⊤ → scDomain b.U → thickBoundary b.U` require **ZERO** open premises (100% strict on published `main` using `n21_2` and `N30_2AnnulusPairing` / `N21_2PlaneCovVec`)!
- `b.U ≠ ⊤ → thickBoundary b.U → large` requires only `ProperExitPremise` (zero `n26_1` premise).
- `b.U ≠ ⊤ → large → Recovers P Z h` uses both `ProperExitPremise` and `IndicesRecoverPremise`.

## Modular Architecture (5 Modules + Root Patch + Probe)
1. **`N26_3Topology.lean`**:
   - `scDomain_imp_thickBoundary` (strict, 0 open premises): open mapping theorem (`AnalyticAt.eventually_constant_or_nhds_le_map_nhds`) gives homeomorphism `localCoord f : D ≃ₜ points U`, compact normal separation in `Sph = OnePoint ℂ` + connected punctured-disk annulus `D \ closedBall 0 r` proves `IsConnected (onSphere U)ᶜ`, and `b.U ≠ ⊤` gives `pt w₀ ≠ pole` in `(onSphere U)ᶜ`.
   - `capacity_ge_of_double_crossing` (strict, 0 open premises): `N39_1.polar_annulus` + `N39_1.sq_lintegral_le` + FTC prove `(4 * π ^ 2)⁻¹ * log (s₀ / ε) ≤ capacity U K` whenever every circle `sphere y₀ ρ` (`ρ ∈ Ioo ε s₀`) meets both `K` and `(points U)ᶜ`.
   - `divergent_of_thickBoundary_ray` & `thickBoundary_imp_large`: passes to subsequential spherical limit `y ∈ (onSphere U)ᶜ` of exit points `w_n` (handling both finite `y = pt y₀` on `Ioo ε_n s₀` and `y = pole` on `Ioo R₀ R_n` by the exact same double-crossing lemma!) and uses monotonicity of `capacity` to conclude `Tendsto (fun n => capacity U (Z x i n).finiteTrace) atTop atTop`.
2. **`N26_3AnnulusApprox.lean`** (strict, 0 open premises):
   - `scale_annulus_test`: scales `N30_2AnnulusTests.exists_normalized_annulus_test` to arbitrary radii with scale-invariant weighted `L²` bound `C₀ / n`.
   - `convolve_cell_test` & `tendsto_convolve_eval`: finite Borel partition `C_j` of `tsupport f` (`j ∈ F`), smooth cell convolution `ψ_j w = ∫ x in C_j, f x * ρ (w - x)`, `∑ j ∈ F, ψ_j = f * ρ`, and pointwise `h (f * ρ) → h f` via uniform `C^m`-convergence on a fixed compact set `K₀ ⊂ U`.
   - `greenCov_convolve_cell_le` & `plane_greenCov_convolve_cell_le`: Hilbert Riesz duality (`N30_2AnnulusPairing.ambient_cov_le_annulus` + `N21_2PlaneCovVec.plane_greenCov_inner`) yields the deterministic bound `greenCov A ψ_j ψ_j ≤ (∫_{C_j} |f|)^2 * ((2π)^3 * C₀ / n)` with NO joint measurability or Bochner integration of random fields!
   - `l2_sub_cond_mean_le`, `l2_circle_sub_cond_mean_le`, `recovers_real_of_l2_tendsto`, `recovers_circle_of_l2_tendsto`.
3. **`N26_3ProperRecover.lean`**:
   - Self-contained `properData_around_local` (acyclic copy of `N30_2Around.properData_around` avoiding `S30Access → S26Inverse`), translation of `Maximal`/`ExitPrescription`/`GreenGiven` back from `around b.U (z j)` to `b.U`, recovery of `(Z_j, N_j) → M_j` from `Z` on `large` via `IndicesRecoverPremise` + `N26_1GeometricRead.readSigma_prefix_index_eq`, and finite-sum `L²` convergence `∑ j ∈ F, M_j (ψ_j) → h (f * ρ) → h f` on every `comb b.U c`, reconstructing `h` via `LQGMetric.pairJInv`.
4. **`N26_3PlaneRecover.lean`** (strict, 0 open premises):
   - Recovers `h x` on `b.U = ⊤` (`b.gauge = .turns p.r`) by recovering:
     - `h x (comb ⊤ c - mass (comb ⊤ c) • unitTest ⊤)` for every `c : CoordJ` via outer annulus `p_*` + mass-zero `η_j = ψ_j - c_j • p_*` + `PlanePrescription` (`n21_2`) + `prefixTo_inj_noLift`, and
     - `h x (unitTest ⊤) ∈ [0, p.r)` via the circular `L²` phase estimator `cis (M_0 ((2π / p.r) • p_*))` + `∑ j ∈ F, M_j (η_j)`, reconstructing canonical `h x = (reduceField p.r (h x)).rep` via `pairJInv ⊤`!
5. **`N26_3Root.lean`** + `S26Inverse_n26_3.patch.md` + `probe_n26_3.lean`:
   - Root theorem `n26_3_of_premises`, 10-line drop-in patch for `IGBlueprint/S26Inverse.lean`, and imported axiom probe.
