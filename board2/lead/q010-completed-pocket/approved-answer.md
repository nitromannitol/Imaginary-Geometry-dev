# Q010 — Terminal excursion in 6.3

**Decision. Approve the additive lemma below. Preserve the frozen statements and definitions, including `Pocket.eligible`, `PocketFields`, `n4_5` and `n6_3`.** No frozen baseline change is authorized or needed here.

C1 found a real gap in the citation at `IG.tex` 2392–2394. The altered right cumulative is `−2−u`, so for `u ≥ 0` even a completed altered A cannot use the legal disjunct. At `p.last = 1` and `c.finish = pole` the chart endpoint gives `p.exit = pole`, ruling out both other disjuncts. The proof of the limiting kernel in 4.5 nevertheless covers this case. Use the following consequence of that proof for **the altered word itself**.

```lean
theorem conditional_completed_pocket {k : ℝ} {w : Word}
    (hk : ordinary k) (hw : w.ready) :
    Conditional (paired k w) Prod.fst Prod.snd (fun c Q =>
      c.finish = pole → ∀ p : Pocket, p.ofChord c →
        InteractingSLE.IsGFFWithBoundaryData Q (p.inPocket k)
          (p.pocketHeights w k) (p.changes w))
```

Take `Q c = (paired k w).condKernel c` throughout, using `N4_5K.isProb_paired` and `given_condKernel`. For just the missing pocket the sufficient guard is **`p.ofChord c ∧ p.exit = pole`**. No separate avoidance hypothesis is needed in the field lemma. Keep avoidance in the comparison and landing events. Completion is tested on the observed chord inside an almost sure assertion. The proof never restarts the driving law conditioned on future survival.

## Why the infinite closing works

Use the coupling and stage reader in `N4_5ConditionalAll.C2` through `hGZ`. On its common conull set put `a = G c`. We have `a.path = c`, generation `hg`, frozen drive `hf`, simple stage `hs`, `hW0` and strict transport `htr`. Either `c.finish = pole` or `p.exit = pole` puts the pole in the trace (for the latter use `N4_5ZE.exit_mem`). Thus `N4_5ZE.life_top_of_pole hg` gives `htop : a.life = ⊤`. Conversely `N4_5I.path_good hg hs htop` gives simplicity and completion at the pole. If component coverage is needed, feed those path facts to `N4_5H.all_pocket` as in `N4_5I.C3`.

After rewriting `hp : p.ofChord a.path`, the exact geometric step is

```lean
have hgood : N4_5ZF.Good a p := Or.inl (Or.inl htop)
have hF := N4_5ZL.frozen_good k w hg hf hs hW0 htr hp hgood
```

This works for every pocket on this chord. `Good` already admits `Before`, which is `a.life = ⊤ ∨ p.last < 1`. The legal implication used in `frozen_eligible` to supply lifetime drops out. At a pole exit `closeTime a p = ⊤`. By `N4_5ZM.disjoint_hull` the whole pocket is active at every finite cut.

Here are the geometric and sign details of `frozen_good` (compare `IG.tex` 1756–1802). The open base survives, and each compact subarc of the open excursion is present by a strict cut, even for closing at infinity. Kernel convergence in the disk normalized at an interior point gives the identity limit, with reflection on the open arcs. Bracketing on those arcs fixes the two ends. In the positive affine normalization of the centered forward map in **right** pocket coordinates the limits are

* the right support end and same-side jumps at or before the opening go to 0,
* the driver and opposite-side jumps go to `−∞`,
* a base mark `r` goes to its actual coordinate `x` with `p.atReal x = r`,
* jumps at or beyond a finite closing go to `+∞`. There is no finite mark beyond a pole closing.

Reflect for a left pocket, interchanging the two infinities. These are limits of normalized jumps. Only strict-time force transport is required. See `N4_5ZH.base_right/base_left`, `N4_5ZJ.driver_lim/oppL_lim/oppR_lim`, `N4_5ZK.start_right/far_right` and their reflections, assembled by `flowData6`. No global lower bound on the cumulatives enters.

The finite Poisson steps have a uniform bound from the sum of absolute jump sizes. On the open base away from changes the surviving jumps give exactly `w.heights k (p.atReal x)`, including the altered interval. On the opposite ray one is between the driver and the opening cluster on the pocket side, giving `p.side.sign * lam k` (`N4_5ZG.pocket_match`). The calibrated real derivative lift is zero at the base, fixing the branch. Writing `φ = localCoord p.chart` and `u₀` for the bounded harmonic extension of these data, the physical mean in this coordinate tends to `u₀ z + chi k * p.arg z`. The field transformation `p.inPocket k` subtracts exactly the latter term. This is the limit in `N4_5W.frozen_of_flow` and its compact-test form `N4_5ZM.tendsto_pair_frozen`.

## Full conditional field on a single conull set

For 6.3, identify the process separately on each open component after taking countable intersections. This avoids extending the measurable pasted mean, the chart selection, or the independence proof in 4.5.

1. Retain the fixed-test `hchar Φ` in `N4_5ConditionalAll.C2`. Its proof uses `condChar_end`, `condExp_end_eq_chord` and `condExp_kernelMean` and has no eligibility hypothesis. For each deterministic `Φ : HTest` it gives almost surely
   \[
   \int e^{i h(\Phi)}\,dQ_c(h)
   =\exp\!\left(i\,\mathrm{kernelMean}(k,w,\Phi,c)
        -\tfrac12\,\mathrm{zeroGFFTestCov}(\mathrm{offTr}(c),\Phi,\Phi)\right).
   \]
   The conditioning is on the whole chord, including what happens after any earlier closing.

2. For the same fixed test prove the following variant of `hmean`, with `G` as above and the pair probability instance in scope.

   ```lean
   ∀ᵐ c ∂(paired k w).map Prod.fst, ∀ p : Pocket,
     p.ofChord c → N4_5ZF.Good (G c) p → tsupport Φ ⊆ points p.dom →
     ∀ m : ℂ → ℝ, N4_5J.PointMean k w p m →
       kernelMean k w Φ c = ∫ z, m z * Φ z
   ```

   For connected compact `K ⊆ H` containing the support and a fixed `z₀ ∈ K`, repeat `N4_5KernelMean.ae_kernel_mean_conn` through `hULim` and `hALim`, omitting `M,hM`. These events involve only the chord. The strict observed times `U n c` tend from below to `C c = min a.life (swallowTime W z₀)`. When `K ⊆ offTr c` the tested `pairAtTime` along them tends to `kernelMean k w Φ c`. These are the measurable compact-limit transfers in that proof, valid for a ready word. The lifetime branch uses the increasing strict announcements of lifetime.

   Now intersect `hGa,hULim,hALim` and take **any** such `p` containing `K` and **any** such `m`. Use `hF` above. The proof of `N4_5ClosingMean.closing_eq` takes `hp : p.ofChord a.path` and `hgood` directly in place of `hp.1` and `good_of_eligible hl hp`. Indeed disjointness from every earlier hull gives `closeTime ≤ swallowTime`. At lifetime the reverse bound for the minimum is immediate, and for earlier closing `N4_5ZQ.pocket_sub_hull hg hs hp hgood` gives it. Thus `C c = closeTime a p`, including `⊤`. By `disjoint_hull` and `N4_5MeanAtTime.pairAtTime_eq` these same tests are the strict stage means. By `tendsto_pair_frozen` they converge to `∫ z, m z * Φ z`. Uniqueness proves the equality.

   Apply the countable `Kc s` argument of `N4_5KernelUnion.mean_of_compacts` with these quantifiers. `N4_5ZQ.exists_Kc` puts even a disconnected test support inside a connected such compact within the pocket. Intersect the full-measure events for all codes before selecting the pocket.

3. Intersect both conclusions for the countable `Φ = N4_5ZR.ψt s j`. Fix a completed chord in this set and any `p.ofChord c`. Put `U = offTr c`, `W = p.dom`. Choose `m` by `N4_5PointMean.exists_pointMean hp k w`. It is locally integrable on `W` by `continuousOn_pointMean`. We have `W ≤ U` by `pocket_sub_offTr` and `U \ W` open by `N4_5J.isOpen_diff_comp` since this is a component. For each `ob s ⊆ W`, `tsupport_ψt` lets us substitute step 2 into step 1. This gives precisely `gCF U m (ψt s j)`. Apply **`N4_5ZR.zbgff_of_char (U := U) (W := W)`**. It gives the entire centered process `IsZBGFFProcess W (offProc W m) (Q c)`, including joint test laws.

4. Use the first two goals of `N4_5ZR.pocketFields_on` with ambient open set now `W`. The chart domain is `W` by `coe_pc_dom hp`, so the split complement is empty. Use `measurable_chartTransport`, `zbgff_pull`, `pull_apply`, `inPocket_eq` and `N4_5J.pocketMean_of_point hp hm`. This gives exactly the displayed boundary GFF assertion, simultaneously for all these charts. There was no exchange of an uncountable family of exceptional sets. The new lemma makes no additional `Across` claim.

## Applying it in 6.3

* In the C1 draft `N6_3CoverSet.coverSet` remove only `(incidentClock .right y c).2 < 1` and its measurability factor. Return `p.ofChord c` in `pocket_of_coverSet` using `incidentAvailable_spec`. Keep completion, the miss and tail conditions, and `p.first < q1 < q2 < p.last`. Then `q2 < 1` follows from `p.last ≤ 1`. The landing arc is strictly interior even at infinite closing.
* In additive variants of the field conversion in `N5_2PocketField` and `N5_2ConditionalBank.conditional_local_records`, take `hp : p.ofChord c` and the single displayed `IsGFFWithBoundaryData` conclusion for this `p,Q`. The same marks and height identities convert it to `wordSteps k (pocketWord p w (-2))`. The two `safe_comparison` calls already use only the geometric part of eligibility. Retain readiness of the recentered word, the record family and `hAmbient`. Obtain ambient almost sure facts by disintegration under the **same** kernel. Use `N6_3CondPos.pos_of_given` with that kernel, adapting the completed-chord predicate through the conditional positivity argument. A bare `PocketFields` hypothesis for arbitrary `Q` cannot supply the missing law.
* On the right pocket the negative ray has height `+λ`, hence `−λ(1+r) = +λ` gives `r = −2` against the excursion. The altered base just left of `y` still has height `−λ(1+u)`, so B sees adjacent left cumulative `u` there. The right total remains `v`. The corridor inequality `κ/2−4 < −2 < κ/2−2` holds for `0 < κ < 4`. No sign restriction on the two totals is added.

This resolves the terminal field step of `IG.tex` 2382–2398, including the two nonnegative totals. It makes no assertion for arbitrary finite-threshold terminal pockets or that mere avoidance always implies completion. The argument is mathematical and based on the cited proof bodies. No numerical assumption or conjecture enters. The additive Lean lemma, its use in 6.3 and independent verification remain for the team. I ran no builds.
