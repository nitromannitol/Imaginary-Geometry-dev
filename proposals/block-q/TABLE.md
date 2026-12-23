# Writer x2 (man-w7): block Q supply, steps 1 and 2 (23 Dec 06:42Z)

## Step 1: built, BUT IT SHOWS NOTHING (06:49Z)
twoGraphs_const assumes RaysExist (hray), which cannot be met: see FINDING-rayversion.md. The lemma is true and
empty. Only hasLaw_update is of use. The module stays on team/x2 and is not merged.
IGBlueprint/Lib/N79GraphAtFault.lean, commit 4b7430d1 on team/x2, pushed. Axioms: propext, Classical.choice, Quot.sound.
hasLaw_update, and twoGraphs_const: a constant pair satisfies the OLD twoGraphs.
Two hypotheses of twoGraphs_const:
- hatom: a single field has probability zero under I.gaussian p (not derived from the GFF here).
- hray (RaysExist): a ray function with the right law exists from EVERY point of every disc of the strip.
  The note ig-78-79-supply.md says "as soon as one good F exists". That is too strong as written: one F for one (U,z)
  only serves arcs inside U. Rays near every point of the path are needed. The fault itself is as described.
The module reads the old graphAt. It will not build once block Q replaces graphAt, so it must go out then or not be merged.

## Step 2: typechecks after two repairs
Joint.lean (made by gen.py) = AboveQ.lean with: the 77.5 text of outerTime, retainedPair, singleEnds; the CURRENT
S78AnnulusData.proposed (records, newer than the one inside AboveQ); the new graphAt and restarts; then n79_1_text,
deeper, n78_1_text, hasLaw_update. Build b3.sh, log b3.log: 0 errors, sorry only in statement texts.
Supply7879.lean as written has two errors (Supply7879.lean here has both repaired, no statement changed):
1. def edgeSteps (l.40 of the original): failed to synthesize Nonempty Steps. Added: instance : Nonempty Steps.
2. theorem hasLaw_update (l.125): Ω X : Type*, but HasLawOn takes Type. Changed to Type.
The root theorems inside Joint.lean (S78Annulus and so on) are those of AboveQ.lean; they also typecheck.
Open at that time: members of RayVersion and EdgeVersion (now in the table below), and the match of definitions with the paper.

## Repaired text: Joint2.lean (06:56Z), made by gen2.py from Joint.lean, build b4.sh, log b4.log: 0 errors
Changed: RayVersion, localRay, the interior clause of graphAt. Nothing else (diff Joint.lean Joint2.lean).
- RayVersion p V O U z F, F : Fld (around O z) -> Curve: F (field restricted to O) = exitPath V, a.e. under
  exitJoint (.flow q 0 0) m V U (all in the coordinate centred at z). No s: the angle is added where F is applied.
- m: still "there is m", now with properData (around U z) m. Without it a meaningless m (no exit law exists,
  exitJoint an unknown measure) would admit an arbitrary F. The choice of m is open (ig-max).
- localRay p I s V O U z h : Curve = F applied to the angular field of O plus pathAngle*chi, translated back to z.
- graphAt, inside the strip: c, z, rational radii d < e < eps < pi, balls V, O, U; z in V; U in the strip;
  A.part a b is a subarc of localRay. The exhaustion index n is gone.
Open at that time: a member of the new RayVersion (now in the table below).

## EdgeVersion has a member (07:18Z)

- Module IGBlueprint/Lib/N79HalfDiscLine.lean (team/x2), `exists_stopped_line_reader`: for flowing k, valid steps b, a ready word
  and |x+c| < ε, the line stopped on first leaving the half disc of radius ε about -c is a measurable function of the field
  in that half disc, a.s. under b.law. Proof: node 4.1 on nests of off-centre half discs, then the radius tends to ε.
- EdgeMember.lean (gen3.py, b7.sh) = Joint2.lean + `edgeSteps_valid` (every cut) + `edgeVersion_member`: for p.good,
  |y-c| < ε and a ready word, `∃ F, I.EdgeVersion p s c ε y F`. 0 errors; axioms propext, Classical.choice, Quot.sound.
  The two lemmas use no sorried statement (the file holds Joint2's sorried statement texts).
- Not shown: anything about graphAt or twoGraphs (with ig-max), or that a ready word exists at a given height.

## Table: the definitions of block Q that differ from main (23 December, 08:00Z)
Compared: AboveQ2.lean (sha256 130f1f1ff46364e1918a4ab5968d30449fc5dbe817f9abcfeccbba0a2fc1685d) with the data files of
S77, S78, S79, S80, S81 on github/main a9b2a79c, comments removed. Changed or new; none is gone. Node statements are not in this table.
The reasons are taken from the notes of ig-max and of seal-77.5 / seal-Q, taken over as they stand. The last field names who supplies a member and how.

The one compiled text is BlockQ.lean (below); the data definitions in it are those of Joint6. Last field: x1's eight rows (board2/x1/TABLE-Q.md,
about 09:27Z, on BlockQ) and c1's ten (board2/c1/TABLE-Q-c1.md) are merged in, with s1's commit 17b8a03a. "Lean" = a member in the file named.
"Paper" = by hand, with the paper label where the author gave one; not compiled, not refereed. "No existence clause" = the definition asks for
nothing to exist: a formula or a record of data.

| definition | reason | who named a member, and where |
|---|---|---|
| retainedPair, singleEnds | They read the time of the second tip at the wrong place (the time of another point). | x1 (board2/x1/TABLE-Q.md), paper: satisfiable, also with two contacts; uses that contact times before a single tip have a greatest one (banksAt), not proved there. |
| outerTime (new) | It is that second time, read at the right point. | No existence clause (a first time). x1 read it with the row above. |
| OuterObservation, its MeasurableSpace | Fields that are functions on an uncountable set made equality of two observations not measurable, so only codes are stored. | No existence clause (a record of data; the condition is good, below). |
| OuterObservation.receivers, .boundary, .diskChart, .auxiliary (now definitions) | They are determined by the stored codes and keep their old names. | receivers, boundary, auxiliary: no existence clause. diskChart: s1, Lean, N78_Member.diskChart_spec, unique by N78_Member.chart_unique (Lib/N78_MemberCut), team/s1 17b8a03a (s1; compiled by s1 over BlockQ 7f6dd1ec8e95, three standard axioms; not built by x2). x1, paper: Riemann map of the component of 0, extended to the closed disk (Torhorst, Caratheodory). |
| OuterObservation.good | It states what the codes must satisfy (both outer lines end at infinity, jumps in order inside one turn). | s1, Lean: N78_Member.exists_good (Lib/N78_MemberCut), team/s1 17b8a03a (s1; compiled by s1 over BlockQ 7f6dd1ec8e95, three standard axioms; not built by x2). |
| AnnularCut, its MeasurableSpace | The fields map and rightBank had the same measurability fault and are determined by the rest. | No existence clause (a record of data; the conditions are fits and marked, below). |
| AnnularCut.map, .rightBank (now definitions) | The ring map is unique once disk angle 0 is at height 0, and the right data are the outer data read through it. | x1 (board2/x1/TABLE-Q.md), paper, short: met by the conformal map of the ring. |
| AnnularCut.fits (new), .marked | The right data and the rotation of the chart were free, so growthLaw was not one law. | marked (with readsTip) and separated: s1, Lean, N78_Member.exists_marked (Lib/N78_MemberCut), team/s1 17b8a03a (s1; compiled by s1 over BlockQ 7f6dd1ec8e95, three standard axioms; not built by x2). fits: x1, paper, short: met by the conformal map of the ring. |
| AnnularCut.openStrip, .diskLift, .diskTurn (new) | Continuous logarithm and argument of the disk coordinate in the strip, in place of principal arguments that jump. | openStrip: no existence clause. diskLift, diskTurn (chosen): x1, paper, short: met by the conformal map of the ring. |
| AnnularCut.edgeAngle (new), .receive | The old set could receive on the wrong side of an outer line, and its lift could change when the stub grew. | edgeAngle (a limit): x1, paper, short. receive: x1, paper only, inside its rows on restarts and growthCut. |
| AnnularCut.crossing, .ordered (new) | crossing is now the ordering conditions and the two landings; ordered is needed alone in crossingKernel. | x1, paper only, inside its rows on restarts and growthCut; not read separately. |
| AnnularCut.crossingKernel | Without "almost every path is ordered" the kernel was not determined. | c1 (board2/c1/TABLE-Q-c1.md), paper: true by lem:matchkernel (independent chordal pieces in the chambers, then the line to the outer edge), with positive mass by lem:annobserver part 1. c1's note 1: a field is not determined by its line, so the clause says nothing about a field; no change needed for truth. |
| AnnularCut.disks, .gap (new) | The old set accepted exchanged ends and pockets on the wrong side, for which no path law exists. | gap: no existence clause. disks: no existence clause (a set); c1, paper: crossingKernel needs one D meeting the outer edge, which the last component gives; chambers are Jordan. |
| AnnularCut.terminalWord | It took arg at real points where nothing fixes it, so the rule did not fix the right edge; legal also excluded the matching interval. | c1, paper: the marks of word p plus the finitely many jumps of the outer data seen from D give a ready word. |
| AnnularCut.takesRight (new), OuterTrial.gaussianAfter | The edge value was asked at all real heights and where the held path lands, which contradicts itself for data that are not 0. | takesRight: a predicate; c1, paper: met by the conditional mean. gaussianAfter: c1, paper: flow line coupling (lem:annobserver), m = 0 outside the region. |
| OuterTrial.remaining, .localObserved | They contained the auxiliary paths, so the attachment point of the moving path was observed, which the paper forbids. | remaining: no existence clause. localObserved: no existence clause (a predicate); c1, paper: asked a.e. of a Q that is free, take it carried by marked cuts. |
| OuterTrial.observationKernel, .tested (new) | The old test clause was false whenever J was not 0, and each order of the two paths needs its own Q with the same law on success. | c1, paper: observationKernel is node 78.1 itself (lem:annobserver + lem:matchkernel); tested: no existence clause (test := decide(success), needs success null-measurable). c1's note 2: the clause holds for R = 0, no harm (78.1 also asks the full law and positive test mass). |
| OuterObservation.height, .matched (new) | Without compatible receivers 79.1 and 80.3 are false. | height: no existence clause. matched: x1, paper (IG.tex subsection 'The outer observation', before lem:annobserver, l. 35440-35463): take as receivers the two designated intervals of an experiment. x1, Lean: matched_cut in board2/x1/Matched.lean, written, its build still queued at 09:33Z, no commit. |
| OuterTrial.deeper (new) | 78.1 must also give trials with cuts of arbitrarily large modulus, which selectedTransitions needs. | c1, paper: image of R restricted to success under passing to a shorter stub, same observation and paths (lem:annobserver, restarts). |
| AnnularCut.physicalMean, .angularField | Principal arguments made the mean jump at every height 2 pi k, so no graph existed and experiment was arbitrary. | x1 (board2/x1/TABLE-Q.md), paper: physicalMean satisfiable (also the conditional mean the Markov clause of grows asks for); angularField satisfiable on the balls used. |
| AnnularCut.graphAt, .pathAngle, .halfDisc, .edgeField, .edgeSteps, .edgeLine, instance Nonempty Steps | The old graphAt chose the ray function after the field (every curve passed), used a seed with a cone at a regular point and knew the angle only modulo 2 pi; the trace clause now excludes the point at infinity. | graphAt: c1, paper: needs only a measurable choice (lineOrConst), interior from RayVersion, edge from edgeSteps and EdgeVersion; two graphs from node 79.1. Still to be proved, not a matter of the words: merging of the flow lines from rational points (IG IV Theorem 1.9), for which c1 knows no tree node. pathAngle, halfDisc, edgeField: no existence clause. edgeSteps: x2, Lean, edgeSteps_valid in board2/x2/EdgeMember.lean (every cut). edgeLine reads the chosen line reader of EdgeVersion (row below). Nonempty Steps is a proved instance. |
| AnnularCut.follows (new) | It is the interior clause and the edge clause of graphAt, shared with lineBefore. Joint4: the interior clause takes 2 eps < pi like the edge clause, so two discs lie in one window of height < 2 pi and the merging of 28.4 applies (c1); the clause asks only that some disc exists, so nothing is lost. | c1: Lib/N79_1Helpers, team/c1 5230579e (short helpers for the all-times clause at rho = 0) |
| AnnularCut.RayVersion (new) | The ray function has to be fixed before the field, on three nested discs. | c1: Lib/N79_1RayMember, team/c1 14172439 (rests on 28.3, so modulo Yu 2.1 and Wang-Wu) |
| AnnularCut.localRay (new) | It applies that ray function to the angular field of one disc. | c3: Lib/N79_1RayWindow, team/c3 24df5e5d (independence of the window) |
| AnnularCut.EdgeVersion (new) | The same for the line started on the left edge, read in a half disc. | x2: Lib/N79HalfDiscLine, team/x2 e8e13b69, and board2/x2/EdgeMember.lean (for a ready word and \|y-c\| < eps) x1 confirms in Lean (board2/x1/Q1.lean), also a ready word at the driver and at the force point. |
| AnnularCut.twoGraphs, .lineOrConst (new) | That the lines land on the outer edge is not proved, so a field without a graph takes the constant curve. | c3: Lib/N79_1TwoGraphs graph_member, team/c3 2dc9997c (committed; read by x2, not built); takes the stopped lines, their measurability and nestedness as hypotheses. |
| AnnularCut.lineBefore (new) | A line that ends inside the strip, so that growth needs no landing. | x1, paper only, inside its rows on restarts and growthCut. |
| AnnularCut.grownAlong (new), .growthCut | At rho = 0 the law of the field does not see the force mark, so the old clause did not fix the mark of the new cut. | x1 (board2/x1/TABLE-Q.md), paper: satisfiable (no contact, contact with the base from either side, self-contact with translates in both turning directions). Its note: 79.1 claims grows for every level, 80.1 states separated for almost every level only, so the proof of 79.1 must give every level. |
| AnnularCut.grownIn (new), .grows | Growth uses a line before the outer edge, not a whole graph. | c3: board2/c3/q-grown.md, on paper only, not compiled, not refereed |
| AnnularCut.restarts (new) | New clause of 79.1: after growth the success test is the same, which Section 80 needs. | x1 (board2/x1/TABLE-Q.md), paper: satisfiable; the forbidden arc is the same before and after growth, and the new conditions in the grown cut fail with probability zero. |
| OuterObservation.diskMean | No function met the old condition when the data are a step function. | x1 (board2/x1/TABLE-Q.md), paper: satisfiable (bounded Poisson integral). |
| AnnularCut.diskField, OuterObservation.diskFieldAtZero | They had a term chi arg z too much. | No existence clause of their own (pull-backs; x1: diskFieldAtZero adds nothing to the pull-back by diskChart, used by 80.5 only). diskField: x1, paper (conformal pull-back). |
| gaussianSteps, unselectedEntrance | The Brownian motion was chosen by a condition that nothing meets. unselectedEntrance has the same repair. | gaussianSteps: x1, paper: entrance argument of the paper (sec:fixedcircle, l. 36893-36955): tilting gives Brownian bridges, reverse martingales the limit, undoing the tilt Brownian motion with a unique initial intensity. unselectedEntrance: x1, paper (sec:fixedcircle, l. 36850-36891): the measures mu_s / H are consistent under growth, so stubs and one field extend countably. |
| AnnularCut.stubMark (new, Joint4), used in OuterTrial.success | No text tied the force mark of the data cut to the stub, so a grown cut was not a function of the observation and the paths (lem:singlestub). | Data cut: x1, paper, lem:singlestub (from the tip the two banks read the two terminal intervals in forward order; a.s. for the trials, from banksAt, via stubGeometry of 77.2, which is open on main). Grown marked cut: x2, paper, board2/x2/Q4.md (lem:singlestub); x2 is writing it in Lean on BlockQ, not compiled yet. |
| AnnularCut.growthMeasurable (new, Joint4; second line Joint5), conclusion of 79.1 | Without measurability of growth in (cut, level) the levels step does not follow and the bind in identity is 0; identity integrates the success probability under a mixture of cuts, so that needs to be measurable too. Supplier: c3, board2/c3/growth-measurable.md (graph argument applied to the law of the trial; success probability = Gaussian mass of the fields with crossing graphs, analytic in the cut, for marked cuts separated a.e.); on paper only, not compiled, not refereed. | x1, paper (a conclusion of 79.1): node 2.3 and uniqueness of the graph make the growth law a marginal on an analytic set, hence universally measurable (lem:wordborel). c3, paper: board2/c3/growth-measurable.md. Lean still needs StandardBorelSpace AnnularCut. |
| AnnularCut.readsTip (new), last existential of .marked (Joint6) | lem:singlestub. Without it 79.1 is false: a stub that is a segment from 0 to 1 and then the circle of radius 1 about 2, once around, back to 1, has a double tip, two heights of the inner edge read it, and `marked` accepted either; with the wrong one no ray continues the stub. Counterexample in board2/lead/Q-TIP.md (by hand). | Data cut of 78.1 at a tip visited once: s1, Lean, N78_Member.readsTip_of_once (Lib/N78_MemberTip), and exists_marked now gives marked with readsTip (Lib/N78_MemberCut), team/s1 17b8a03a (s1; compiled by s1 over BlockQ 7f6dd1ec8e95, three standard axioms; not built by x2). Grown cut: named for s3 by ig-general 08:59Z (J.driver = the preimage of cis (e.w J.time)); paper, lem:singlestub. |
| OuterTrial.success | It now asks stubMark of the data cut (lem:singlestub). | x1: a definition; 78.1 claims it has positive probability. Paper: lem:annobserver item 1 (with lem:openprop, lem:banktrial); the conjunct stubMark costs nothing (stubMark row). |

The two rows above and the change to follows are in Joint5.lean, sha256 a3724ac0f9aea2d65d6ae9368dfaaac07c50e3994b03f41e6221e7dd096ae961 (0 errors). Joint6.lean ca3b50b9a799 adds readsTip to it; ig-general: ig-max confirms Joint6.

rightBank (Joint4 and Joint5 alike; w2: it is valid as Steps only inside (0, 2 pi)): no clause asks rightBank.valid. Its value is read only through rightHeight: in takesRight, terminalWord and harmonicCylinder the height is excluded when it lies in rightBank.changes mod 2 pi (0 is in that set), and in slope it is only integrated (bankMean), where one point has measure zero.

## BlockQ.lean: block Q in one file (23 December, 09:19Z)
sha256 7f6dd1ec8e9575086e114c2456d5033504498a67d4ae0cc26e52b013c2893acd. Made by mkQ.py from Joint6.lean and AboveQ2.lean.
Compiled by b17.sh (receipt 1223-090737-neon1, log b17.log): 0 errors, 12 warnings, all `sorry` in the 12 node statements.
The same text cut after Section 77 and after Section 78, each with only the imports main has at that place, also has 0 errors
(BlockQ-77.lean, BlockQ-78.lean).
- Definitions: those of Joint6. OuterTrial.deeper now stands at the end of the S78AnnulusData section.
- Node texts, each once: 78.1 = the words of n78_1_text; 78.2 with I.outer.matched p; 79.1 = the words of n79_1_text;
  80.1 to 80.5 as in AboveQ2 (M.matched p); 81.1, 81.2, 81.3, 77.0 as on main. No _text names, no test lemma.
- Diffs against github/main 653a479c3: BlockQ.diff (sha256 93f9a8951bc95d5e1d3dff874b95d5ab19fc95c7af3b65b521d13e134b4216a2),
  per file in BlockQ-diff/. It passes `git apply --check` on the base tree 4a985770, whose block Q files differ from
  main only in S81Ends.
- No diff for S77SupportData, S81EndsData, S81Ends. On main, 81.3 is now proved (Lib.N81_3Fin.corrected): keep that proof.
  BlockQ.lean has `sorry` there only because that module still imports the old definitions.
- Compiled on team/x2 (4a985770). The imports of the five modules BlockQ.lean starts from are the same files on main 653a479c3.
  NOT built: the other modules on main that import a changed block Q file (e.g. S77Ordered, Lib/N77_2FinDefs, Lib/N77_3FinDefs,
  Lib/N81_3FinDefs, Lib/Stm77_3, Lib/DefectA06Cut). Whoever releases must build those.
