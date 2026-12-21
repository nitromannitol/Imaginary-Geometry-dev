# MATH QUESTION (formalization) — C1, 2026-12-21T07:51:45Z: measurability of the pass pair for 8.2

## Facts (pinned Mathlib in the claude1 tree)
- Mathlib/MeasureTheory/Measure/Map.lean:99 defines `Measure.map f μ` as follows: if `AEMeasurable f μ`, the
  pushforward; else, if `μ = 0`, then `0`; else `dirac Classical.ofNonempty` (a fixed arbitrary point).
- Mathlib/MeasureTheory/Measure/Typeclasses/Probability.lean:124 has an unconditional
  `instance : IsProbabilityMeasure (map f μ)` for `IsProbabilityMeasure μ`.

## Consequences for 8.2 (lem:inwardshieldlimit)
1. In the frozen 7.3 (S07:35), the clause `IsProbabilityMeasure (bufferedWalks k s u M)` follows automatically
   from `IsProbabilityMeasure P`. Under the older convention, where map = 0 off AEMeasurable, it implied
   AEMeasurable (bothPasses k s u) P. Now it implies nothing.
2. n8_2 compares `shieldLaw k .left (u.changeTop (b n)) M` with `shieldLaw k .left u M`, both built from
   `directWalkLaw = P.map (bothPasses …)`. If the pass pair of one wall is not a.e. measurable, its law is
   the fixed arbitrary Dirac mass, and the Lean statement no longer says what IG.tex says. Any proof must
   therefore establish `AEMeasurable (bothPasses k .left w) ((passWord k .left w).field k)` for the walls
   involved: valid walls in pocket coordinates.
3. What the frozen 7.3 does give: `Pass.fresh` (Laws.Given) gives AEMeasurable of the end history, hence of
   `arc`, and of the down pass's end history, hence of `down.arc`. But
   `downArc = down.arc.map (retained.chart ∘ exchange)` with `retained = incident arc side.opp.sign`, which is
   chosen by Classical.epsilon. Its measurability in the field needs measurable dependence of the incident chart
   on the chord. Lib/ChartChoice.chart_eq_of_spec gives only uniqueness.

## Question
Where should `AEMeasurable (bothPasses k s w) ((passWord k s w).field k)` (valid w, ordinary k) come from?
- (a) A Lib theorem about the definitions, likely owned with the 7.3 construction (N1), since 8.1's shield
  clause has the same dependency; or
- (b) another intended source.

## What C1 does meanwhile (no statement changed, no admission)
8.2 Lib takes it as an explicit named premise, `N8_2Root.PassesMeasurable k`, next to the exact 7.3 premise
`N8_2Half.N73`:
`n8_2_of_core h73 k hk (hmeas : PassesMeasurable k) (hcore : TopCore k) M hm u hu h b hc hb` gives the body of
`u.shieldLimit (fun n => u.changeTop (b n)) k .left M`.
The only use is `walksInHalf_of_n73`, through `ae_map_iff`.
