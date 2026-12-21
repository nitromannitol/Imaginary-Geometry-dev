# Plan for Node 29.6 (`IGBlueprint.n29_6` in `IGBlueprint/S29Banks.lean`, 198 open descendants)

## Target Frozen Statement
```lean
theorem n29_6 (p : Seed) (hp : p.good) (hk : p.q < 4) :
    (∀ᵐ e ∂p.rayLaw, ∀ t, e.freshTip t → e.banksAt t) ∧
    ∀ U m, properData U m → ∀ V, exitWindow V U →
    ∀ᵐ x ∂exitJoint p m V U, ∀ t ≤ x.1.exitTime V, x.1.freshTip t → x.1.banksAt t
```

## Module Architecture (`IGBlueprint/Lib/N29_6*.lean`, `S29Banks`-free & `S22`-free acyclic closure)

1. **`N29_6Frontier.lean`**:
   - Transfers the full `LocalWindowFull` + rational `g q ∈ Ioo 0 (2π)` + `PeriodicFrontier` bundle from `N23_1StationaryFrontier` to `p.rayLaw` via `RadTransfer.ae_map_of_leftInverse` (exact same lift as `N23_1StationaryLawLift.ae_inward_frontiers_rayLaw`).
   - Proves `X_mem_Ioo_of_freshTip`: at any real fresh tip `e.freshTip t`, picking rational `s < t` close enough for `LocalWindowFull` gives `τ < r` (since `radialTip W r ∈ circle` would force `e.η t ∈ e.trace s`, contradicting `freshTip`), so `RadialWindowForceRead` yields `radialInv W r (cis (W r + g r)) ∈ circle ≠ radialTip W r = radialInv W r (cis (W r))`, hence `e.X t ∈ Ioo 0 fullTurn`.
   - Proves `periodicFrontier_at_freshTip`: propagates `PeriodicFrontier (e.inward a).W (fun r => 2*π - e.X (a + r)) ((t - a).toNNReal)` to EVERY real fresh-tip time `t` and EVERY rational `a < t` using a rational mesh + one final `PeriodicFrontier.step_of_small_window`.

2. **`N29_6Banks.lean`**:
   - Pure deterministic proof of `banksAt e t` from `e.generated`, `Continuous e.X`, simple `logLift l`, `e.freshTip t`, `e.X t ∈ Ioo 0 fullTurn`, and `∀ a : ℚ, (a : ℝ) < t → PeriodicFrontier (e.inward a).W (fun r => 2*π - e.X (a + r)) ((t - a).toNNReal)`.
   - `R_empty_or_greatest`: `R = {v | v < t ∧ ∃ u < v, e.η u = e.η v}` is bounded away from `t` and closed in `Iio t` (via `‖l v - l u‖ ≥ 2π`), so either `R = ∅` or `∃ v u, IsGreatest R v ∧ IsGreatest {r < v | e.η r = e.η v} u`.
   - `curve_eq_of_simple_trace`: two continuous injective `RawCurve`s with identical trace and identical endpoints define equal `Curve`s (via monotone homeomorphism of `unitInterval` → `matchCost = 0`).
   - `banksAt_of_R_empty`: for `R = ∅`, `z_f ∈ liftedBase W j` for all `a < t` → `e.inv t (cpt (e.v t)) = pt 0`, and both `outerArc t .right` and `outerArc t .left` are simple arcs from `pt 0` to `pt (e.η t)` with trace `(e.prefixTo t).trace`, hence `= e.prefixTo t`.
   - `banksAt_of_R_nonempty`: for `R.Nonempty`, `e.η '' Icc u v` separates `0` from `∞` so `pt '' e.trace a ∩ closure (e.domain t) = ∅` for `a ≪ 0`; hence `z_f ∈ liftedStrand W r j ∩ liftedStrand W r (j + 1)`, yielding `r₁ ≠ r₂ < t` with `e.inv t (cpt (e.v t)) = pt (e.η r₁) = pt (e.η r₂)`, `outerArc t .left = e.portion r₁ t`, `outerArc t .right = e.portion r₂ t`. Four-case `before_force`/`after_force` check proves `max(r₁, r₂) = v` and `min(r₁, r₂) = u`!

3. **`N29_6ExitTransfer.lean`**:
   - Proves `banksAt` invariance under `liftRay`/`addIndex` (shifting `U` by `2π k`) and under `absolute T` for `t ≤ T`.
   - Transfers `∀ᵐ e ∂p.rayLaw, ∀ t, e.freshTip t → e.banksAt t` to `exitJoint p m V U` (for `t ≤ x.1.exitTime V`) via already-proved `N22_1.exists_absolute_exit_with_source` + `N22_1.forward_absolute_exit_graph_ac` + `ExitUniquePremise` (`∃! J', ExitPrescription p m V J'`).

4. **`N29_6Root.lean` + `S29Banks_n29_6.patch.md` + `probe_n29_6.lean`**:
   - Exports `n29_6_rayLaw` (100% UNCONDITIONAL!) and `n29_6_of_exitUnique` (conditional ONLY on exact original `n22_1` uniqueness premise `ExitUniquePremise`).
   - Patch wires `n29_6` in `IGBlueprint/S29Banks.lean` with zero frozen statement changes.
