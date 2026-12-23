# Does group L's 77.5 give the two open clauses of ribbon_supply? (23 Dec, 17:03 UTC)

Read: proposals/leo-77-79 at commit 026624e7 (branch, not main). Its N77_5PairRoot.lean (56b715ef2c8e) has no sorry and
replaces `77.0/N77_5PairRoot.lean` (ours, two sorry). By reading only: nothing compiled here.

## retained_measurable
1. Not word for word: `retained_meas` and `singleEnds_meas` of the root are two theorems, at `s t : Q`, with `hray` (proved there: `rayWords`).
2. The mathematics is there at real levels: the six lemmas of Lib/N77_5RayOuter they use all take `(s t : R)`.
3. So they apply at u+s, u+t, under the almost sure geometry of `geometry_ae`; `u` and `SingleTips` are not needed.
4. AEMeasurable is proved on P, so `.restrict` gives our clause; `retainedPair`, `singleEnds`, `outerTime` are the same words (their `outerAt` has the body of `outerTime`).
5. Missing: only the two proofs of the root repeated at real levels, over their text of block Q (it cannot be imported together with the scratch block).

## pair support (PairSupportAE)
1. Not word for word: no single theorem; the root glues `support_first`, `support_second`, `support_product` into `pairSupport`, all at `s t : Q`.
2. At real levels already: `Lib.N77_5Second.support_second` (any data map and set), `Lib.N77_5FinFst.support_first`, `Lib.N77_5Tips.tips_free`.
3. Not at real levels: `Lib.N77_5FinPrd.support_goal` (its `AtData` says `s t : Q`) and the root's helpers `keeps_ae`, `stubs_kept`, `tips_free`.
4. `keepsStubs`, `ribbonPair`, `supportAt` are the same words; `pairSupport` and `inStubRibbons` differ only in writing `x.2.outerPart` for `outerPart x.2` (same body).
5. Missing: those four restated at real levels (four lines of the N77_5Fin* files name Q; not tried, so I do not know that the proofs go through unchanged), then the three glued.
