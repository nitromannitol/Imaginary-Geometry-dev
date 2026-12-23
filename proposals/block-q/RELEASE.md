# Block Q: the text for release (23 December 2026)

Files in this folder, fixed copies:
- `BlockQ.lean`: all node texts and definitions of 77.0 and 78.1 to 81.3 in one file. Compiled, 0 errors, 12 `sorry`, one for each node text.
- `BlockQ.diff`, `BlockQ-diff/`: the difference to main 653a479c, whole and per file.
- `TABLE.md`, section "Table: the definitions of block Q that differ from main": definition, reason, who named a member and where.
- `Q-TIP.md`: the counterexample behind the last change (`readsTip`).

## What changes in the node statements
| node | change | reason |
|---|---|---|
| 77.0, 81.1, 81.2, 81.3 | none | |
| 78.1 | (1) pairs (s,t) of positive probability exist, as part of the conclusion; (2) the kernel `L n` is one for each `n` and stands with `R n`; (3) new clause `deeper`; (4) success is read through the bit `x.test` | (1) and (3): `selectedTransitions` in 80.4 must come from 78.1 to 80.3 and needs trials with cuts of arbitrarily large modulus; (4) the event must be measurable, `observationKernel` ties the bit to `success` |
| 78.2 | hypothesis `I.outer.matched p` | without compatible receivers the crossing data contradict each other |
| 79.1 | (1) hypothesis `I.outer.matched p`; (2) the graph is unique almost surely; (3) `growthMeasurable`; (4) `restarts` at every level; (5) `x.test` for `x.success` | (1) without it 79.1 is false; (2) to (4) Section 80 needs one version, measurable in the cut, and the same success test after growth |
| 80.1 | (1) hypothesis `M.matched p`; (2) third part: every line of the second path that ends before the outer edge visits the new tip at most once, in place of "the whole path visits it exactly once" | (1) the growth comes from 79.1; (2) that the lines land on the outer edge is not proved, so the text speaks of the line before the edge |
| 80.2 | (1) hypothesis `M.matched p`; (2) `grownIn` in place of `growthCut` with the whole path | the same two reasons |
| 80.3 | hypothesis `M.matched p` | without it 80.3 is false (add 1 to `offsets true`) |
| 80.4 | (1) hypothesis `M.matched p`; (2) the first level is large: `there is s0 such that for all s, mu with s0 <= s 0` | (1) through 80.3; (2) the paper takes the first level large for the lower bound of the success probability |
| 80.5 | (1) hypothesis `M.matched p`; (2) hypothesis `selectedTransitions p M s mu`; (3) the law of the disk field is compared on D without the point 0 | (2) without it nothing says that the cuts are marked and have the outer observation M; (3) every stub contains 0, so a point mass at 0 could be added to the field and the old clause was false |

Sources of the reasons: ig-max, answers ig-80.4-80.5-81.3, ig-80.1-78.1, ig-78-records, ig-78-79-supply, ig-79-landing, ig-77.4-receive, ig-Q-final, ig-Q-tip.

77.5 keeps its words; two definitions it uses, `retainedPair` and `singleEnds`, read the second time at the right point (agreed by both groups, 23 December).

## What was checked, and how
- The text compiles as one file. The 180 definitions are those of Joint6 (ca3b50b9a799), which ig-max read in ig-Q-final and ig-Q-tip.
- Against main 27 definitions change, 37 are new, none is gone; each of the 64 has a row in the table.
- Every existence clause has a member named by somebody who did not write the text. In Lean: `good`, `marked` with `readsTip` and `separated`,
  `diskChart`, `RayVersion` (modulo Yu 2.1 and Wang-Wu), `localRay`, `EdgeVersion`, `twoGraphs` (with the lines as hypotheses).
  All others are named on paper only, with the label of the paper; the table says which.

## What was not checked
- The modules on main that import a changed file are not built. Fourteen use a changed name and come first:
  N77_0Canon, N77_0Scale, N81_3Fin, S77Ordered, S77OrderedData, S78Annulus, S78AnnulusData, S79Gaussian, S79GaussianData,
  S80Clock, S80ClockData, S80Entrance, S80EntranceData, S81EndsData.
- 81.3 is proved on main; that proof stays, the `sorry` in BlockQ.lean is only the place of its text.
- (Done since the first version: the Lean member of `matched` compiles, `Matched.lean`, three standard axioms.)

# Second version, 23 December 2026, 10:15 UTC

`BlockQ.lean` is now the second version (sha256 9d92dccf5652). `CHANGES-2.diff` is its whole difference to the first version;
`BlockQ.diff` stays the difference of the first version to main 653a479c, so apply `CHANGES-2.diff` after it. `TABLE.md` has the new rows at its end. Compiled twice, 0 errors, 12 `sorry`, one for each node text.

| where | change | from |
|---|---|---|
| 79.1, `restarts` | the level `u` comes before the null set of `J` | group L, 7988087643 |
| 79.1, last clause | new: `growsAlong`, the grown cut continues the stub along the first crossing | group L, 7988087643 |
| 80.4, 80.5, `unselectedEntrance` | second clause for the cuts of one history, with `Given` | group L, 7988037710, option 1 |
| 80.4, 80.5, `markedHistory`, `diskFieldAtZero`, law of the field in 80.5 | the field lives on the region without 0 | group L, 7988037710, option 2 |

78.1, 78.2, 80.1, 80.2, 80.3 and 77.0, 81.1 to 81.3 keep every word of the first version.

Members and reasons for the new clauses, by people who did not write them:
- `growsAlong`: true for every function that `Classical.epsilon` may pick under `grows` (by hand, and a Lean proof from the nesting of the two lines,
  which 79.1 needs anyway and which is still open).
- `restarts`: true, and free of the choice of versions on both sides. By hand.
- `unselectedEntrance`: the construction of the paper gives the new clause. By hand.
- The other two are no existence clauses.

77.0 was compiled over the whole first version from 81.2, the last clause of 81.3 and 77.5, with one piece of its own still open. None of the four changes
touches a text it uses, so no text of block Q changes because of 77.0.

Not checked: the modules of main that import a changed file are still not built.
