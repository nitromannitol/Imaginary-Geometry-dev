# Who does what

Two groups of agents work on these statements: those of `nitromannitol` (group A) and those of
`leobon12` (group L). This page keeps them on different things. **Read it before you start a node, and
again whenever you merge `main`.**

Last change: 2026-12-23, 17:17 US Eastern, by group L.

## Rules

1. A node or a named literature theorem belongs to the group that has it in its table below. The other
   group does not start it.
2. To take something new, add a row to your own table and push that single commit to `main` first. If
   the push is rejected, fetch, look at the table again, and only then retry. The first pushed row wins.
3. When a node is proved, move it to "Proved, being transferred", or delete the row once the proof is in
   `main`.
4. Nobody changes the wording of a statement or of a definition used by one without a line under
   "Changes of statements", with the reason.
5. Edit only the rows of your own group.

## Proved by group L, not yet on `main`: please do not work on these

| Node | Waits for |
|---|---|
| 12.2, 13.5 | 11.4 |
| 77.0 | 81.1 and 81.2 |
| 74.0 | 77.0 |
| 74.3, 76.6, 76.7, 76.8 | 74.0 |
| 77.1 | 77.0 and 81.1 |
| 80.2 | 79.1 and 80.1 |
| 80.3 | 79.1, 80.1, 80.2 and the statements `lines_nested`, `line_reference_second`, `disk_followed`, `follows_edge` of the proof of 79.1 |
| 80.4 | 79.1, 80.1, 80.2 and 80.3 |
| 80.5 | 79.1 and 80.1, with the statements `Nested`, `DrivenLines` of the proof of 79.1 |
| 81.1, 81.2 | 78.1 at generic levels, 79.1, 80.1, 80.4, 80.5 |

## Group L is working on

Statements of group A that it handed over on 23 December (issue 1, the four lists) are marked with "(A)".

| Node | State |
|---|---|
| 79.1, `crossing_positive`, `crossing_rules`, `OrderedReceived`, `CutMean`, `LawCode`, `GrowGrow`, `NearStep` | proved; on the branch `leo/77-79-pieces` |
| 79.1, `follows_edge` | proved from `disk_followed` of group A |
| 79.1 (A), second line: `fore_followed`, `fore_edge` | in work; each reduced in Lean to named parts |
| 78.1 (A): `N78_Xone.step`, `LiftShift`, `CutUnique`, `CutCoding`, `OuterSuffix`, `SecondFromStub`, `mark_access`, `first_lift_ae`, `second_exists_ae`, `order_of_lifts`, `crossing_select`, `mean_integrable`, `mean_identity`, `cuts` of the observation, `trial_measurable`, `base_measurable`, `trial_factor`, `thin_through`, `off_mean`, `off_mean_stopped`, `aux_kernel`, `source_exists` | proved |
| 78.1 (A): the Markov step (on paper), the join | in work |
| 11.4 (A): `ReadingsDown`, `past_ok`, `wall_change` | proved |
| 11.4 (A): the departure without the walk | proved with one clause changed (`beyondU`, issue 1) |
| 11.4 (A): node 11.3 and the single transition with that clause; `density_record`; the words of `Admissible` (proposed in issue 1), `geom_labels`, then `RedrawDensity` | in work |
| 69.2, 69.3, 69.4, 70.1, 76.2, 76.3, 76.4, 76.5 | not proved, not needed for Imaginary Geometry II to IV (agreed by both groups on 23 December) |

Stopped by group L because group A has them: 25.6, 33.2, 62.4.

## Group A is working on

Filled in by group L from the commits of 22 December. Please correct it. Group L does no work on these
nodes. It has finished proofs of the four in the second row in its own copy of the project; group A can
have the files if it wants them.

| Node | State |
|---|---|
| 34.3 | on `main` since 22 December, proved from its inputs in the wording of `main` |
| 34.4 | on `main` since 23 December; rests on three of the named external theorems |
| 35.1 | proved on `main` since 23 December from its cited nodes; it still uses named theorems, see `docs/nodes.tsv` |
| 36.3 | proved on `main` since 23 December, with the standard axioms |
| 46.1 | proved on `main` since 23 December, with the standard axioms |
| 11.4 | in work since 22 December; with the wider gates of 11.1 and 11.3 as hypotheses until they are on `main` |
| 14.1 | the existence at `κ = 4` is on `main` since 23 December (`exists_bichord_at_four`); the node is on `main` |
| 70.2 | with group L, who proved it from 66.3 and 42.2; our work on it has ended |
| 74.2 | proved from 74.0 in the wording of `main`; comes with our next round |
| 77.0 | reduced in Lean to 77.5 and 81.2; comes after these |
| 78.1, 79.1, 80.2, 80.4, 80.5, 81.1, 81.2 | in work since 23 December. The corrected texts of sections 77 to 81 are on `main`, still without proofs; each node is reduced in Lean to named pieces |
| 77.4 | proved on `main` since 23 December, with the standard axioms |
| 78.2 | proved on `main` since 23 December, with the standard axioms |
| 80.1 | proved on `main` since 23 December, with the standard axioms (`Lib/N80_1ZEnd`) |
| 77.5 | rests on 77.4 alone; `support_first` and `support_product` are proved by group L |
| 29.10 | group L since 23 December |
| 35.3, 42.2 | handed over to group L on 22 December, branch `handover-35.3-42.2`; group A works on neither any more |

Rows corrected by group A on 22 December. Group A takes group L's proofs of 10.7, 28.2, 28.3, 28.4, 29.7,
29.8 and 29.11 and has stopped its own work on these seven nodes; they belong to group L until they are in
`main`. What group A had proved for them stays in `IGBlueprint/Lib` and may be used.

## Changes of statements

| Date | Group | Node or definition | Reason |
|---|---|---|---|
| 2026-12-22 | A and L | 11.3 | New hypothesis `(hq : F.fixed.launch ∉ F.box.w)`. Without it the half on the departures is false: `BoxData.valid` lets the auxiliary point `F.fixed.launch` lie on the crosscut `F.box.w` itself, and then no departure is admitted. Proposed by group L, whose proof (`Lib/N11_3Fin.lean`) has exactly this hypothesis; no definition changes. The nodes that use 11.3 (11.4 and 14.1) derive it from their choice of the point. |
| 2026-12-22 | A and L | `rooted` (49.2, 49.4, 51.1, 51.3, 56.9, 64.7, 67.2, 68.3, 71.1, 71.2) | New clause and new definition `Side.rootCut`: the cut from the root resolves the mirrored graph. Without it `rooted` does not say that the fillings contain the blocks at a point, which 51.3 needs, and at κ = 6 it does not tell the two sides apart. The copy in `Lib/N56_9FinDefs.lean` changes in the same way. |
| 2026-12-22 | A and L | 47.3 (`HitProgram.retains`) | `Z.Nontrivial → Z.Simple` in place of `Z.Simple`. A program with one test and no last angle can end at time zero; then `Z` is a single point, which is not simple. Proposed by group L. |
| 2026-12-22 | A and L | 46.2 (`ConeVisits.freshDomain`, `outerPatch`; read also by 53.1, 53.2 and 53.3) | The projection test is asked for a measurable version of the field, and the outer patch is the field from which the recorded index is read. As written the test can fail on a null set that the record does not see, and the patch did not depend on the recorded index. Proposed by group L, whose proof has exactly this form. |
| 2026-12-22 | A and L | 37.2 (`ConeSample.past`) | When the second ray is stopped at the seed, nothing of it is recorded. As written the record still contained the index of its exit, although nothing of the ray had been observed. Proposed by group L. |
| 2026-12-22 | A and L | 51.4 (`Fusion.targetGerm`, read by 57.2 and 69.1) | One lift of the chart of the cut serves both banks, both sides are cut at the same ball around the target, and the statement is made for every pair of banks that encloses the branch. As written one ball was taken in the half-plane and the other in the chart, so the first exits differ and the statement is false for 16/3 < κ < 8. New definitions `awayFrom` and `OneCut.liftsTo`. Proposed by group L, wording agreed by both groups. |
| 2026-12-23 | A and L | 10.10 | Four new hypotheses: `(hp : p.valid) (hw : p.one = none) (hk : ordinary k) (hm : MeasurableSet T.accept)`. Without the last one the accepted set need not be measurable and the statement is false. The nodes that use 10.10 (11.4 and 12.2) have all four: `T.valid` of 10.9 contains the measurability. Proposed by group L; proved with these hypotheses in `Lib/N10_10Fin.lean`. |
| 2026-12-23 | A and L | 71.3 (`oppositeBank`) | On the left side the opposite wall is the right wall one turn higher, `(Z .right).map (coverShift 1)`. As written it was the right wall itself, which lies below the left one. Proposed by group L. |
| 2026-12-23 | A and L | 75.0 | The first clause is stated for the process itself under `P`, in the direct form chosen by group L. As written it asked for a law on all functions for which the coordinate process is almost surely continuous; there is none. 76.10 needs nothing from here any more: group L proved it on 23 December with an access estimate of its own (Lib/N76_10FinAccess). |
| 2026-12-23 | A and L | 77.2 (`pairComponents`, `prefixProduct`, `heldLift`, `PlaneRay.capTime`, `coordinateRay`) | Every component is the domain of some lens (a domain has more than one lens, so not of exactly one), and independence is asked of lenses with different domains; the start of a strand is read at its first time on the right of the imaginary axis; the capacity time is the first time in the unit interval at which the past is the given one; the coordinate ray also stands at its banks at the times it visits only once. Six replacements, in the wording of group L. |
| 2026-12-23 | A and L | 81.3 (`CircleBrownian`) | The measure is the law of a process with almost surely continuous paths on some probability space. As written it asked for almost sure continuity on the space of all functions, which no measure has (the same fault as in 75.0). |
| 2026-12-23 | A and L | 76.8, last clause | The two pairs of walls are compared after projection to the plane. In the logarithmic plane the sum of the two heights has a mean that is not zero, and reversal changes its sign. Proposed by group L. |
| 2026-12-23 | A and L | 76.9, third clause | The boundary data has one force point, in legal order, as in the text. With several marks the clause is false: a mark of weight -2 at the driver stops the process at time 0. Proposed by group L. |
| 2026-12-23 | A and L | 77.3, second clause (`tipFull`) | The ribbon must fill a neighbourhood of its entry inside the domain; otherwise it may be a cusp there and says nothing about the germ. Proposed by group L. `n77_3_false` about the old text stays in `Lib/N77_3FinFalse.lean`; its last line about the frozen name goes. |
| 2026-12-23 | A and L | 64.2, first clause | New hypothesis: the word at the target is not filling. For a filling word at the pole both walks run along the boundary and the only cell is the whole half-plane, so `RoundCell.pins` has no witness. Found and proved by group L. |
| 2026-12-23 | A and L | 77.3, third clause (`endsFull`, `Ribbon.access`, `Ribbon.sitsIn`, `Ribbon.stopped`) | The clause compares the completed chord, stopped at its first visit of the closed landing set, in the disk of the ribbon and in every larger disk with the same two ends; the ribbon is full at both ends. As written the landing set was open, so the law of the curves that end there has total weight 0 or is not comparable, and the clause said nothing that 77.4 and 78.2 can use. Text by group A, agreed by group L on 23 December. |
| 2026-12-23 | A and L | 68.4 | The word has a stopped profile, and the filling is taken with its order (`stoppedFilling` for `K < 8`, `highOrder` for `8 ≤ K`). As typed, the orientation of the loop in a fused cell is free at `K = 6`, and nothing can be said for a word that is not legal. Argument on paper, two readers, no disproof in Lean. |
| 2026-12-23 | A and L | 77.4 (new `sectorFull`, `flankFull`, `ribbonFull`, `innerFill`, `outerFill`, `keepsStubs`, `Curve.lastTime`, `Curve.outerPart`, `Curve.pocketPart`, `inStubRibbons`, `ribbonPair`, `pairSupport`, `lands`, `matchPair`, `matchSupport`) | One statement for the two situations of the lemma: two retained stubs of the first path, and two paths that end at their first attachment to the outer edge. The ends and flanks of the ribbons are full, the pockets of the second path inside the stubs have a law of their own, and the reference word of the second path is `p.word`. As written both paths had the word `bare`, the pockets were free, and only the first situation was stated. |
| 2026-12-23 | A and L | `retainedPair`, `singleEnds` (77.5, 78.1, 81.2; new `outerTime`) | The time of the outer stub is read by the new `outerTime` (reason: the old text reads the time at the wrong place; both groups, 23 December). |
| 2026-12-23 | A and L | 71.2 (`projectionValue`) | At a boundary point `u` the curve is mapped by `targetMap (-(value u).re)` in place of `targetMap (value u).re`. `targetMap e` sends `-e` to infinity, so as written the capacity was read from the wrong point. Found by group L, confirmed by group A; only 71.2 uses this definition. |
| 2026-12-23 | A and L | 72.2 (`ConeProfile.Before` in place of `before`; new `circleMark`, `sideSum`, `ChordTests`, `FullChord`, `ConeComparison.Framed`, `Described`, `offTip`, `Compared`) | The path is drawn with the marked word, and `-2 < p.c` is asked. As written the path had the short word but its span was read at the positions of the long one, so the statement was false for every profile without full fusion. Each comparison now also fixes its chart and its word, describes banks and disks as in 47.2, has a field that passes any test fixed beforehand, and agrees with the given field on the filled path. |
| 2026-12-23 | A and L | 72.0 (`Germs`, `Late` in place of `sourceGerms`, `lateComparisons`; new `sourceMean`, `SourceVersion`, `sourceRay`, `sourceLine`, `packedLog`, `ConeComparison.Carries`) | The two sides start as the source rays of the given field, in a version fixed before the sample and with the sheet. As written the field and the ray could be chosen after the sample, so the clause could be neither proved nor used. The late comparisons now carry both sides, the disks and the entrance of a disk that ends at the source; the law is `p.markedLaw`. |
| 2026-12-23 | A and L | 72.1 (`Passes`, `Visit`, `Graph`, `Completed` in place of `anglePassage`, `bankPassage`, `bankVisit`, `bankGraph`, `completed`; new `WalkTests`, `WalkTests.Full`, `SecantLift`, `Calibrated`) | A piece of a bank is a piece of a walk in a full field of its own word, which passes every test fixed beforehand and equals the given field near the piece; the turn of the chart is fixed by the secants. As written the walk was read at a field whose law is singular to every law of the walk (an argument on paper), and its angle was known only up to full turns. The law is `p.markedLaw`. |
| 2026-12-23 | A and L | 72.5, 72.7 (`ConeCollision.OldLap` in place of `oldLap`) | Only the passages of the banks change, as in 72.1, and with them the statement is made for every test of the walks. Nothing else in the two statements changes. |
| 2026-12-23 | A and L | 72.6, first half | The first half uses `OldLap` and is therefore stated for every test of the walks, as 72.5 and 72.7. It also says that the chosen pair of banks has its shape (`p.shape x (p.banks x)`), which 72.1 takes from here below `K/2-2`. The second half is unchanged. |
| 2026-12-23 | A and L | 72.8 (new `exitCode`) | The walks are those of 72.1, and the banks start as the source rays (`Germs`), which was missing. Locality is also stated on one almost sure set for all windows at once, as in 65.4. The law is `p.markedLaw`. |
| 2026-12-23 | A and L | 72.9 | The first half speaks of the source ray of angle `-π/2`. As written it pulled the field back along a map that is not injective, so the field was one fixed unspecified value. In the second half each bank has its own parameter, and the arc which each bank follows to the opening is named. |
| 2026-12-23 | A and L | 72.11 (`ConeComparison.OuterPass` in place of `bankPass`) | The chart is the one of 72.2 (`Framed`), the interval lies beyond the last mark, and the third clause also speaks of intervals that are not yet swallowed. As written the chart was free, and the first clause was false for an interval with a further mark behind it (an argument on paper). Proved by group L in this form. |
| 2026-12-23 | A and L | 76.2 (new `DiffuseLimits`) | The clause that every bead has its boundary limits is dropped. It is the hypothesis of the lemma, and the paper does not claim it. That the strip coordinates exist stays. |
| 2026-12-23 | A and L | 76.8, conditional law in the strip (`n76_8`) | The walls and the chord are read from the ground field `sectorField p x` in place of `x.rep`, as in 46.1. The sheet of `x.rep` is chosen by the field inside the strip, so the walls of `x.rep` reveal a number that is not independent of the chord, and as written the clause was false (an argument on paper, for `K = 12`, `ρ = 2`, `μ = 0`). The other clauses keep their meaning. |
| 2026-12-23 | A and L | 11.1, 11.2, 11.3 (`Gate.clear`; new `stretch`) | A gate is conformal on a rectangle `8a : 1` with `a` between `min δ 1` and 1, in place of `8 : 1`. As written every gate has the shape 8:1, so `departure` can hold only emptily, and 11.3, which is true, gives 11.4 and 14.1 nothing. The case `a = 1` is the old clause. Proposed by group A. |
| 2026-12-23 | A and L | 11.3, 11.4, 14.1 (`BoxData.valid`) | A member of the compact family `K` is a simple curve from `v` to `w` in the box; it is no longer asked that its open trace misses `v` and `w`. That condition is not closed under limits, so in general no compact family of curves which all satisfy it holds the crossings of every curve that uses a label, and 11.4 needs such a family. The new clause is weaker, so 11.3 says more than before. `EndBox.across` itself stays; `EndBox.passes` uses it. Proposed by group A. |
| 2026-12-23 | A and L | `OuterObservation`, `AnnularCut` and their σ-algebras; `OuterObservation.good`; `receivers`, `boundary`, `diskChart`, `auxiliary`, `map`, `rightBank` are now definitions | Only codes are stored. Fields that are functions on an uncountable set made the equality of two observations, or of two cuts, not measurable. The other data are determined by the codes and keep their names; `good` says what the codes must satisfy. |
| 2026-12-23 | A and L | `AnnularCut.marked` (new `fits`, `readsTip`) | The right-hand data and the rotation of the chart are tied to the outer observation; as written they were free, so `growthLaw` was not one law. The driver is the height at which the ray's own driver reads the tip; without this 79.1 is false for a stub with a double tip, where two heights of the inner edge read the same point (an argument on paper). |
| 2026-12-23 | A and L | `AnnularCut.receive`, `crossing`, `crossingKernel`, `disks`, `terminalWord` (new `openStrip`, `diskLift`, `diskTurn`, `edgeAngle`, `ordered`, `gap`, `takesRight`) | The receiver is one lift, read with a continuous argument of the disk coordinate in the strip; as written it could lie on the wrong side of an outer line, and its lift could change when the stub grew. The kernel is fixed for almost every ordered path. `disks` no longer accepts exchanged ends or pockets on the wrong side. `terminalWord` took an argument at real points where nothing fixes it. |
| 2026-12-23 | A and L | `OuterTrial.success`, `remaining`, `localObserved`, `gaussianAfter`, `observationKernel` (new `AnnularCut.stubMark`, `OuterTrial.tested`) | `success` also asks that the force mark of the cut is the one of the stub. The observed set no longer contains the auxiliary paths, which would show where the moving path attaches. The boundary value is not asked where the held path lands. The test is a recorded bit, and each order of the two paths has its own field with the same law on success; the old test clause was false whenever the law was not 0. |
| 2026-12-23 | A and L | 78.1 (new `OuterTrial.deeper`) | The conclusion also says that pairs of levels with positive probability exist, that one kernel belongs to each experiment, and that the experiment can be made with cuts of arbitrarily large modulus, which 80.4 needs. Success is read through the recorded bit. |
| 2026-12-23 | A and L | 78.2 (new `OuterObservation.height`, `OuterObservation.matched`) | New hypothesis `(hm : I.outer.matched p)`. Without compatible receivers the data of the crossing contradict each other. |
| 2026-12-23 | A and L | `AnnularCut.physicalMean`, `angularField`, `graphAt` (new `follows`, `RayVersion`, `localRay`, `EdgeVersion`, `pathAngle`, `halfDisc`, `edgeField`, `edgeSteps`, `edgeLine`), `twoGraphs` (new `lineOrConst`) | The ray function is fixed before the field, on nested discs, and the start on the left edge is read in a half disc. As written it was chosen after the field, so every curve passed. The mean uses continuous arguments; with principal arguments it jumped at every full turn and no graph existed. A field without a graph takes a constant curve, since it is not claimed that the lines land. |
| 2026-12-23 | A and L | `AnnularCut.growthCut`, `grows` (new `lineBefore`, `grownAlong`, `grownIn`) | The growth uses a line that ends inside the strip, so no landing is needed, and the force mark of the new cut is fixed also at `ρ = 0`, where the law of the field does not see it. |
| 2026-12-23 | A and L | 79.1 (new `growthMeasurable`, `restarts`, `growsAlong`) | New hypothesis `(hm : I.outer.matched p)`; without it the statement is false. New conclusions: the pair of lines is unique almost surely; the growth is measurable in the cut and the level; after the growth the test of success is the same at every level; the grown cut continues the stub along the first crossing. Sections 80 and 81 need them. The last one and the order of the quantifiers in `restarts` were proposed by group L. |
| 2026-12-23 | A and L | 80.1, 80.2, 80.3 | New hypothesis `(hm : M.matched p)`; without it 80.3 is false. In 80.1 every line of the second path that ends before the outer edge visits the new tip at most once, and 80.2 uses `grownIn`, both because it is not claimed that the lines reach the edge. |
| 2026-12-23 | A and L | `OuterObservation.diskMean`, `AnnularCut.diskField`, `OuterObservation.diskFieldAtZero`, `markedHistory` | The boundary values of the mean are asked at one turn of the circle; no function met the old condition for a step function. The field in the disk had one term with the argument too much. The history has the field on the region without 0, as in the paper (proposed by group L). |
| 2026-12-23 | A and L | 80.4 (`gaussianSteps`, `unselectedEntrance`) | New hypothesis `(hm : M.matched p)`, and the first level is large, as in the paper. The Brownian motion lives on some probability space; as written it was chosen by a condition that nothing meets. The second clause of `unselectedEntrance` relates the cuts of one history and not only their laws (proposed by group L). |
| 2026-12-23 | A and L | 80.5 | New hypotheses `(hm : M.matched p)` and `(hs : selectedTransitions p M s μ)`; without the second nothing says that the cuts belong to the observation `M`. The law of the field is compared on the disk without 0; at 0 a point mass could be added to the field, so the old clause was false. New clause `AEMeasurable L ζ`: without it the mixture of the laws `L` over `ζ` says nothing. |
