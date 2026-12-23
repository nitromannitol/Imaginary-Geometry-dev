# Finished pieces of 77.5 and 79.1 (group L), not for `main`

Everything here is proved: no `sorry`, and `#print axioms` of each theorem below reports only `propext`, `Classical.choice` and `Quot.sound`.
The files are compiled over the agreed texts of block Q (version 2), not over `main`, so they stay on this branch until these texts are on `main`.

| Theorem | File in `Lib/` | Whose text |
|---|---|---|
| `Lib.N79_1.crossing_positive` | `N79_1PosFin` | `Steps79.crossing_positive`, word for word |
| `Lib.N79_1.crossing_rules` | `N79_1RulDone` | `Steps79.crossing_rules`, word for word |
| `Lib.N79_1.orderedReceived` | `N79_1RulDone` | `OrderedReceived` (`N79_1Ord`), the repaired form of `OrderedLines`: one of the two lines lands in its receiver |
| `Lib.N79_1Gwg.growGrow` | `N79_1GwgTop` | `GrowGrow` of `Transport79.lean` |
| `Lib.N79_1Lwc.lawCode` | `N79_1Lwc` | `LawCode` of `Measurable79.lean` |
| `Lib.N79_1Clo.cutLocal_of_parts` with `Lib.N79_1Cov.coverHalf` | `N79_1CloFin`, `N79_1CovHlf` | `CutLocal` of `Markov79.lean`, from `NestedStep` and `DrivenStep` |
| `Lib.N79_1.nearLines` | `N79_1PosFin` | each line runs in small windows along a ray or an edge line, for both lines |
| `Lib.N77_5FinFst.support_first`, `Lib.N77_5FinPrd.support_goal` | `N77_5FinFstAll`, `N77_5FinPrdAll` | `support_first`, `support_product` of `N77_5PairRoot.lean` |
| `Lib.N77_1Fin.lifts_ordered` | `N77_1FinHeld`, already on `main` | `lifts_ordered` of `N77_5PairRoot.lean` |
| `RayLemma.future_outside`, `hasRay_of_selfOrdered`, `stubGeometry_of_selfOrdered` | `N77_5FinRay` | `RayWords` of `N77_5PairRoot.lean` |

`N77_5PairRoot.lean` is your root of 77.5 with these pieces put in. Its statements are unchanged; `ae_fibre` stands earlier, and there are two new
helpers, `keeps_ae` and `rayWords`. The only open theorem below `n77_5_root` is 77.4.

## `follows_edge`: two inputs left

`Lib.N79_1Fed.follows_edge_of_two` (`N79_1FedLast`) proves your `follows_edge` (`Lines79.lean`), word for word, from two statements:

- `DiskFollowStep` (`N79_1FedRepDsk`): the followed line in a disk, that is your `disk_followed`;
- `StayRepeatStep` (`N79_1FedRepPts`): the stay at a repeated contact. This one is ours and in work.

## Names of imports

| Import in these files | Your file |
|---|---|
| `IGBlueprint.Lib.GaMarkov79`, `GaMeasurable79`, `GaTransport79` | `proposals/79-1-open/Markov79.lean`, `Measurable79.lean`, `Transport79.lean` |
| `IGBlueprint.Lib.GaLines79` | `proposals/79-1-open/Lines79.lean` |
| `IGBlueprint.Steps79` | `proposals/block-q/Steps79.lean` |
| `IGBlueprint.Lib.RingGrowth`, `RingGrowthDefs`, `RingGrowthGrow` | the same names on `group-a/79-1-open` |

All other imports are on `main` at `08086873`, or in this folder. To compile: put `Lib/*.lean` into `IGBlueprint/Lib/` over the texts of block Q.
