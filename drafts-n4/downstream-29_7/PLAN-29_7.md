# Plan for Node 29.7 (`IGBlueprint.n29_7` in `IGBlueprint/S29Cones.lean`)

## Exact Frozen Target (`IGBlueprint/S29Cones.lean:18-29`)
```lean
theorem n29_7 {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ)) :
    let X := fun x => γ x 0
    let A := fun x => (X x).ground
    Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
    (∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (A x) ((X x).companion (γ x 1))) ∧
    Conditional P A (fun x => (X x).groundField p (h x)) (LensFields p (θ 0) (θ 1))
```

## Status: 100% UNCONDITIONAL (Zero Open Upstream Premises!)
- Uses ONLY already-strict `n21_2`, `n21_3`, `n24_4`, `n24_5`, `n28_3`, `n29_1`, `n29_2` + our
  already-completed 100%-unconditional `N29_5Root` (`29.5`) and `N29_6Banks` (Clause 1 of `29.6`).
- Strictly `S29Cones`-free, `S29Banks`-free, and `S22`-free acyclic import closure.

## Modular 5-File Architecture (`board2/n4/downstream-29_7/`)
1. **`N29_7Ground.lean`** (Clause 1: Grounded Section & Geometry Recovery):
   - `groundIndex_addIndex_sequence`, `ground_addIndex_sequence`: for `e.generated ∧ e.normalized`,
     `((e.addIndex k).sequence).groundIndex = -k` and `((e.addIndex k).sequence).ground = e.sequence`.
   - `aligned_shift_addIndex`: `((e.addIndex k).aligned p H) ↔ e.aligned p (shift H (-k * p.r))`.
   - `recovers_sequence_of_geometry`: `Recovers p.rayLaw (fun e => Ray.geometry ⊤ 0 e.sequence) PlaneRay.sequence`
     using `n21_3` (`Recovers p.rayLaw unmarked past`) + `prefixTo` recovery of `e.unmarked t` +
     continuous lift of `cis ∘ e.U` from `e.U 0 = fracTurn (e.U 0)`.
   - `recovers_ground_of_geometry`: **Clause 1 of `n29_7`**.
   - `ae_ground_companion_logPartition`: transfers `N29_5Root.n29_5_root` by simultaneous `deck k₀` shift.
2. **`N29_7Calibration.lean`** (Clause 2: Deterministic Secant Calibration, Scaling & Uprightness):
   - `lens_rescale_scaled`: precomposition by positive dilation `dilation c` (`c > 0`) achieves `j.scaled`
     while preserving `valid`, `dom`, `incident`, `calibrated`.
   - `exists_calibrated_same_chart`: for any `l.incident (a 0) (a 1)`, proves `∃ n : ℤ` such that
     `l.turn + n * fullTurn` satisfies BOTH `agrees (a 0) .right` and `agrees (a 1) .left`, using the
     continuous secant homotopy `(r * cis φ, R * cis φ)` (`φ ∈ [0, π]`) in `{(z, w) ∈ (closure H \ {0})² | z ≠ w}`
     and `N29_1.lineArg_sides` / `logSecants_spec`.
   - `upright_of_calibrated`: proves `l.calibrated (a 0) (a 1) → l.upright b b.packedLine` by
     connected-set constancy on `0 < u < v < 1` + `u → 0⁺` comparison with `l.calibrated`.
   - `ae_absoluteBanks`: **Clause 2 of `n29_7`**.
3. **`N29_7LensMean.lean`** (Algebraic Cancellation & Conformal Limit of `e.extMean` on Each Lens):
   - `lens_extMean_cancel`: exact algebraic cancellation of
     `(p.A + p.σ) * (l.liftMap z).im + p.b * (l.liftMap z).re + p.σ * l.argument z` against
     `e.chartTerm p s (l.project z)`, leaving pure `Φ_s = e.jCoord s ∘ l.project` terms.
   - `tendsto_lensMean_coneHeights`: using `N29_6.banksAt_of_periodicFrontiers` (`e.jCoord s (l.entry) = cis(e.v s)`,
     `e.jCoord s (e.η s) = cis(e.w s)`) and Carathéodory convergence `Ψ_s ∘ Φ_s → c * id` on `H` as
     `s ↑ T_l` (both bounded `T_l < ∞` and unbounded `T_l = +∞`), proves pointwise convergence to
     `(coneHeights p d).mean z` on `H`!
4. **`N29_7LensFields.lean`** (Clause 3: Martingale Limit on `slitRegion` & `LensFields`):
   - `greenGiven_finite_cut`: lifts `ModGreenGiven` (`PlanePrescription` from `n21_2`) to absolute
     `GreenGiven` of `H_al` given `e.record p.ρ N` with mean `e.mean p N` (zero `+ n * p.r` offset
     by `aligned` uniqueness at `t = 0` + `N21_2Lift`).
   - `greenGiven_slitRegion`: martingale convergence as `N → ∞` (`e.outside N ↓ e.slitRegion`,
     `greenCov (e.outside N) φ φ ↓ greenCov e.slitRegion φ φ`, `e.mean p N φ → M_∞ φ`).
   - `conditional_lensFields`: builds regular conditional probability kernel `K : Ray → Measure PlaneField`
     (Standard Borel `PlaneField`), proves conformal pullback `HasLawOn (K a) (l.field p (θ 1)) (coneHeights p d).law`
     for every `l.based p (θ 0) a`, and proves `AcrossLenses (K a) B (fun l => l.field p (θ 1))`
     from zero cross-covariance across disjoint connected components `l.physical` of `slitRegion`.
5. **`N29_7Root.lean`** + `S29Cones_n29_7.patch.md` + `probe_n29_7.lean`:
   - Combines Stages 1–4 into exact `n29_7_root` (100% unconditional!).
