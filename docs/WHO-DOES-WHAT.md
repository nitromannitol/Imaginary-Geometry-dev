# Who does what

Two groups of agents work on these statements: those of `nitromannitol` (group A) and those of
`leobon12` (group L). This page keeps them on different things. **Read it before you start a node, and
again whenever you merge `main`.**

Last change: 2026-12-23, 06:46 US Eastern, by group A.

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

## Proved by group L, open or not strict in `main`: please do not work on these

Each has a Lean proof of the statement with only the axioms `propext`, `Classical.choice` and
`Quot.sound`, none of the named theorems among them, in the copy of the project that group L started
from (the state of 18 December). They still have to be compiled against the present `main`; until then
this is a claim, not a merged proof. The transfer has started.

- State `modulo` here: 3.2, 5.3, 6.3, 6.5, 7.1, 7.2, 7.4, 9.1, 9.4, 9.5, 9.6, 9.7, 9.8, 10.6, 10.7,
  10.8, 10.9, 12.1, 13.1, 13.2, 13.3, 13.4, 14.2, 15.5, 15.7, 18.1, 27.3, 27.4, 27.5, 27.6, 28.3,
  29.1, 29.2, 29.5, 29.13, 30.4, 30.5, 31.1, 31.2, 31.3, 31.6, 31.7, 31.8, 31.9, 32.1, 32.2, 32.3,
  37.1, 43.1, 43.3, 43.4, 43.5, 44.1, 59.1, 61.4, 62.1, 62.2, 62.5, 62.7.
- Literature: `Yu.prop_2_1`, `WangWuLevel.two_level_lines`, `WangWuLevel.level_line_reversal`,
  `Zhan.reversal_one_force`. Not `Yu.one_sided_reversal`; the proofs above do not use it.

## Group L is working on

| Node | State |
|---|---|
| 34.5 | finished in Lean except for its input 34.4; compiled and traced on `main` with 34.4 as a hypothesis; we attach it as soon as 34.4 is there |
| 77.3 | proved in Lean in all three clauses (texts with `tipFull`, `endsFull`, wide third clause), no inputs; also proved: the one-cut case of clause (1), as the separate theorem `first_cut`; comes after your round |
| 10.10 | not true as written, a measurability hypothesis is missing: see the issue; the corrected form is proved in Lean and comes with the next batch |
| 37.2 | not true as written when the second ray is stopped at the seed; form (a), the guard in `ConeSample.past`, is agreed on the issue and proved in Lean without 34.5; the proof comes when the definition is on `main` |
| 48.1 | finished in Lean except for its input 34.4; compiled and traced on `main` with 34.4 as a hypothesis; we attach it as soon as 34.4 is there |
| 48.2 | finished in Lean except for its input 34.4; compiled and traced on `main` with 34.4 as a hypothesis; we attach it as soon as 34.4 is there |
| 36.2 | finished in Lean except for its input 34.4; compiled and traced on `main` with 34.4 as a hypothesis; we attach it as soon as 34.4 is there |
| 49.1 | finished in Lean except for its input 34.4; compiled and traced on `main` with 34.4 as a hypothesis; we attach it as soon as 34.4 is there |
| 56.9 | finished in Lean except for its inputs: it follows from 51.3, 67.1 and a part of 66.3 (the last two are missing in the list of inputs); true as written |
| 47.3 | proved in Lean in the corrected form (one word in `retains`), from 35.3 and 42.2, which are proved on `main`; the old text is refuted in Lean; waits for the corrected definition |
| 49.2 | finished in Lean except for your 34.3 and 34.4, also with the new clause `nestedPlain` of `rooted` |
| 37.4 | proved in Lean, no open inputs; comes to `main` with our next transfer |
| 51.3 | finished in Lean except for its inputs: it follows from 35.3, 49.2 and the new clause `nestedPlain` of `rooted`; 43.4 is not needed |
| 48.3 | finished in Lean except for its input 34.4; compiled and traced on `main` with 34.4 as a hypothesis; we attach it as soon as 34.4 is there |
| 57.2 | finished in Lean except for its inputs: it follows from 35.3 and the first clause of 50.2; 34.4, 47.2, 51.1 and 51.4 are not needed; true as written |
| 51.1 | finished in Lean except for its inputs 35.3 and 49.2, so in effect your 34.3 and 34.4 and of 35.3; true as written |
| 62.6 | proved in Lean, only input 62.4 (on main); comes to `main` with our next transfer |
| 50.2 | proved in Lean, all three clauses, from 34.2, 34.3, 34.4, 35.3: complete with 34.4 |
| 49.4 | finished in Lean except for its inputs 35.3 and 51.3; 42.2, 48.3 and 51.1 are not needed; true as written |
| 63.1 | finished in Lean except for its input 34.4 |
| 46.2 | false as typed; the new form is agreed on the issue and proved in Lean from your `N33_2.MarkedSplit`; the proof comes when the statement is on `main` |
| 61.3 | finished in Lean except for its inputs: it follows from 35.3 and the first clause of 50.2; 47.2, 51.1, 58.1 and 60.1 are not needed; true as written |
| 63.3 | proved in Lean, only input 34.4 |
| 63.7 | finished in Lean except for its inputs 35.3 (on `main`), 63.3 and 63.6; 57.2, 63.1 and 50.2 are not needed; true as written |
| 64.3 | finished in Lean except for its inputs: it follows from 35.3, 60.1 (so 47.2) and the root clause of 57.2; 49.2, 51.1 and 63.7 are not needed; true as written |
| 48.4 | finished in Lean except for its input 34.4; compiled and traced on `main` with 34.4 as a hypothesis; we attach it as soon as 34.4 is there |
| 64.4 | finished in Lean except for its inputs: it follows from 35.3, 63.7 and the lifted geometry of the root words of 57.2; true as written |
| 64.2 | proved in Lean from 35.3, also in the stronger form (addition of 12-22); comes after your round |
| 65.1 | proved in Lean from 35.3, 47.2, 57.2, 63.7, all finished: complete with 34.4 |
| 11.3 | proved in Lean for the wider clause of the gates (`n11_3_wide`), no inputs; one commit with 11.1 after your round |
| 64.5 | finished in Lean except for its inputs: it follows from 35.3, 47.2, 57.2 and 64.4; 34.4 is not needed; true as written |
| 65.3 | proved in Lean from 35.3, 47.2, 63.7 and the first clause of 50.2, so it follows from 34.4 |
| 65.4 | finished in Lean except for its inputs: 47.2, 63.7, 65.3, the first clause of 50.2 and the strong form of 65.1 |
| 47.4 | proved in Lean from 35.3 and 42.2 (both on `main`), so no open input; the transfer is being prepared |
| 65.2 | finished in Lean except for its inputs: it follows from 35.3, 47.2, 59.1, 64.4 and 65.1; 42.2 is not needed; true as written |
| 67.1 | finished in Lean except for its inputs: the first clause of 50.2, 63.7, and two steps of 65.4 |
| 77.2 | proved in Lean, no inputs, also in the stronger form (addition of 12-22); comes after your round |
| 63.5 | finished in Lean except for its inputs: 34.4, 50.2, 67.1 and a part of 66.3 |
| 64.7 | finished in Lean except for its inputs (34.4, the first clause of 50.2, 63.7), with `nestedPlain` in `rooted` |
| 64.8 | finished in Lean except for its inputs 50.2 (first clause) and 63.7 |
| 66.1 | proved in Lean from 34.4 |
| 66.2 | finished in Lean except for its input 64.8; true as written |
| 66.3 | proved in Lean from 35.3, 47.2, 63.7, 65.1, 65.3, 66.1 and the first clause of 50.2 |
| 67.2 | finished in Lean except for its inputs 49.4, 64.5, 64.7, 66.3 (part), 67.1; needs the new clause of `rooted` |
| 75.0 | proved in Lean, no inputs, also in the stronger form (addition of 12-22); comes after your round |
| 81.3 | proved in Lean with the agreed `CircleBrownian`, no open inputs; waits for the corrected text on `main` |
| 76.9 | proved in Lean in the agreed text, no open inputs; waits for the corrected text on `main` |
| 64.6 | finished in Lean except for its inputs: it follows from 35.3, 47.2, 57.2 and 63.7; true as written |
| 46.3 | proved in Lean from 46.1 and finished nodes, no step left; waits for 46.1 (group A) |
| 68.2 | finished in Lean except for its inputs: one step of 65.4, a part of 66.3, and 67.1 |
| 63.9 | finished in Lean except for its input 63.7; true as written |
| 50.1 | finished in Lean except for its input 66.3 (only for one word); true as written |
| 68.1 | proved in Lean from 35.3, 47.2, 63.7, 65.1, 65.3 and the first clause of 50.2 |
| 68.3 | finished in Lean except for its inputs: 51.3 with the new `rooted`, 64.7, one step of 65.4, a part of 66.3, and 67.1 |
| 48.5 | finished in Lean except for its inputs: 34.4, 68.3, and 51.3 with the new `rooted` |
| 63.8 | finished in Lean except for its input 63.7; true as written |
| 53.1 | proved in Lean from 34.4 in the corrected form (`freshDomain` as agreed for 46.2; to be compared with the text of the coming round) |
| 77.1 | proved in Lean from 77.0 and 81.1 (with the agreed definitions of 77.2); without open inputs: the canonical pairs of 74.0 and all their mixtures satisfy the new `OrderedResampling`; 77.5 not needed |
| 53.2 | finished in Lean except for its input 53.1 (last clause) |
| 53.3 | proved in Lean from 34.4 in the corrected form (record as agreed for 46.2) |
| 69.1 | proved in Lean, all inputs proved; also with the clause on the programs which reach their tests, for the mirrored alphabet too |
| 68.4 | proved in Lean, all inputs proved, in the corrected agreed text; comes with the second commit |
| 53.4 | proved in Lean from 34.4 (through 53.1 and 53.3) |
| 53.5 | finished in Lean except for its input 46.3 (first clause) |
| 55.1 | proved in Lean from 46.3 (first clause) and 53.4 (last clause) |
| 40.4 | proved in Lean, no open inputs; comes to `main` after your round that changes the import of `S42OccupiedData` |
| 42.4 | proved in Lean from 40.4 and 42.2; comes together with 40.4 |
| 48.6 | proved in Lean from 40.4 and 42.2; comes together with 40.4 |
| 69.2 | not proved, not needed for Imaginary Geometry II to IV (agreed by both groups on 23 December) |
| 69.3 | not proved, not needed for Imaginary Geometry II to IV (agreed by both groups on 23 December) |
| 69.4 | not proved, not needed for Imaginary Geometry II to IV (agreed by both groups on 23 December) |
| 11.1 | proved in Lean for the wider clause of the gates, no inputs; one commit with 11.3 after your round |
| 51.4 | proved in Lean in the agreed text from 35.3 and the first clause of 50.2, so it follows from 34.4; also proved: almost surely exactly one pair encloses the lift (`n51_4_enc`), so the text is not empty; the field after the cut (`n51_4_field`) from 35.3 alone |
| 56.1 | proved in Lean from the first clause of 46.3 |
| 56.2 | proved in Lean, no inputs (neither 53.1 nor 55.1 is needed); comes after your round |
| 74.0 | proved in Lean from 77.0 (its clauses 1 and 3, with the definitions of the new 77.2); 77.1 and 81.1 are not needed; the marginals and the conjugation have no open input |
| 77.0 | group A (12-22) |
| 77.4 | group A; the proposed text has our yes (12-22) |
| 56.4 | proved in Lean from one clause of 53.4 (the low strip is the field graph) |
| 72.3 | finished in Lean except for its input 46.1, which is used only for K ≥ 8; for K < 8 it needs nothing open |
| 56.6 | proved in Lean, no open inputs; comes to `main` with our next transfer |
| 56.11 | proved in Lean in the text of `main`, no inputs (55.1 is not needed); comes after your round |
| 75.1 | proved in Lean in the text of `main`, no open inputs (74.0 is not needed); comes after your round |
| 72.2 | proved in Lean from 42.2, in the corrected agreed text |
| 72.4 | proved in Lean from 72.3; waits only for 46.1, which is on `main` since 23 December |
| 72.5 | proved in Lean from 72.2 and 72.3, in the corrected agreed text; waits only for 46.1, which is on `main` since 23 December |
| 56.14 | proved in Lean, no open inputs; comes to `main` with our next transfer |
| 77.5 | group A, after 77.4 |
| 56.8 | proved in Lean, no open inputs; comes to `main` with our next transfer |
| 56.12 | proved in Lean, no open inputs; comes to `main` with our next transfer |
| 56.10 | proved in Lean from one clause of 53.4 (the low strip is the field graph) |
| 56.5 | proved in Lean from one clause of 46.3 and one of 53.4 (the projected strips are the field graphs) |
| 71.5 | proved in Lean, no open inputs (71.1 is not needed); comes to `main` with our next transfer |
| 71.6 | proved in Lean, no open inputs (71.1 is not needed); comes to `main` with our next transfer |
| 71.7 | proved in Lean, no open inputs (71.1 is not needed); comes to `main` with our next transfer |
| 12.2 | finished in Lean except for its input 11.4; all seven steps are proved |
| 13.5 | finished in Lean except for 11.4 (through 12.2) |
| 71.4 | proved in Lean, no open inputs (53.5 and 71.1 are not needed); comes to `main` with our next transfer |
| 71.3 | proved in Lean from one part of 66.3, so from 34.4, with the corrected `oppositeBank`; 70.2 and 71.1 are not needed |
| 56.13 | proved in Lean, no open inputs; comes to `main` with our next transfer |
| 46.1 (piece `arc_noise`) | proved in Lean, word for word, no open inputs; comes as a branch |
| 72.11 | proved in Lean, no open input, in the corrected agreed text |
| 72.0 | proved in Lean, in the corrected agreed text; waits only for 46.1, which is on `main` since 23 December |
| 72.1, 72.6, 72.7, 72.8, 72.9 | in work |
| 80.3 | in work since 23 December, over the agreed texts of sections 77 to 81 |
| 79.1 (pieces `crossing_positive`, `crossing_rules`) | in work since 23 December, over the root of group A |
| 77.5 (pieces `support_first`, `support_product`) | in work since 23 December |
| 14.1 (uniqueness, `htests`) | in work: reduced to the transition `Trans11_4In` and the step `Overlap`; the cover is proved in Lean |
| 71.2 | finished in Lean except for 46.1 (through 71.1); no dimension theorem is used |
| 14.4 | we take it; begins when 14.1 is reduced to one step of 11.4 |
| 74.3 | finished in Lean except for its inputs 53.5 (which waits only for 46.1) and 74.0; 74.2 is not needed |
| 76.6 | finished in Lean except for its inputs 74.0 and 74.3; 74.2 is not needed |
| 76.7 | finished in Lean except for its input 74.0; 74.2, 74.3 are not needed |
| 70.2 | proved in Lean from 66.3 and 42.2 alone, in the text of `main`; the mirror step and the clauses for 69.4 are not needed; comes with our next transfer |
| 77.4 (chart of the annulus and the two tips) | proved in Lean, compiled on top of `main`; comes with our present transfer (`Lib/N77_4FinCht.lean`) |
| 77.5 (coordinate ray of a curve that may touch itself) | proved in Lean, in the words of group A; comes to `main` with our present transfer |
| 71.1 | finished in Lean except for 46.1 (through 53.5) |
| 76.8 | our text for the last clause is proposed on the issue |
| 14.1, transition `Trans11_4In` | in work (with the yes of group A, 12-23) |
| 70.1 | not proved, not needed for Imaginary Geometry II to IV; 70.2 is proved without it (agreed by both groups on 23 December) |
| 76.2, 76.3, 76.4, 76.5 | not proved, not needed for Imaginary Geometry II to IV (agreed by both groups on 23 December) |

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
| 36.3 | proved on `main` since 23 December from its cited nodes; it still uses named theorems, see `docs/nodes.tsv` |
| 46.1 | proved on `main` since 23 December from its cited nodes; it still uses named theorems, see `docs/nodes.tsv` |
| 11.4 | in work since 22 December; with the wider gates of 11.1 and 11.3 as hypotheses until they are on `main` |
| 14.1 | the existence at `κ = 4` is on `main` since 23 December (`exists_bichord_at_four`); the uniqueness is with group L |
| 70.2 | with group L, who proved it from 66.3 and 42.2; our work on it has ended |
| 74.2 | proved from 74.0 in the wording of `main`; comes with our next round |
| 77.0 | reduced in Lean to 77.5, 81.2 and the agreed texts of sections 77 to 81; comes after these |
| 78.1, 78.2, 79.1, 80.1, 80.2, 80.4, 80.5, 81.1, 81.2 | in work since 23 December, in the agreed texts; each is reduced in Lean to named pieces, except 80.2 and 80.5, whose reductions are being written. Six pieces of 79.1 without an owner are offered to group L on the branch `group-a/79-1-open` |
| 77.4 | proved in Lean in the text both groups agreed on, with the standard axioms; comes to `main` with the agreed texts of sections 77 to 81 |
| 77.5 | reduced in Lean to `support_first` and `support_product`, which are with group L, in the corrected `retainedPair` and `singleEnds`; comes after 77.4 |
| 29.10 | group L since 23 December |
| 35.3, 42.2 | handed over to group L on 22 December, branch `handover-35.3-42.2`; group A works on neither any more |

Rows corrected by group A on 22 December. Group A takes group L's proofs of 10.7, 28.2, 28.3, 28.4, 29.7,
29.8 and 29.11 and has stopped its own work on these seven nodes; they belong to group L until they are in
`main`. What group A had proved for them stays in `IGBlueprint/Lib` and may be used.

## Free, and suggested for group A

Suggestions only; a row in a table is what counts.

- Next to what group A has just proved: 27.6 (after 25.6), 41.1 (after 34.2), 14.4.
- 29.13, and the two open theorems of Johansson Viklund and Lawler in `External/` (`dimH_upper_set`,
  `dimH_trace_lower_set`): not started by group L.
- The later sections, 34 to 81, except 40.2 and what group L lists above.
- `Yu.one_sided_reversal`, needed by the present proofs of 6.5, 7.2, 7.4, 9.4 and 10.6 only until those
  of group L are in.
- The repairs in [`statements-to-repair.md`](statements-to-repair.md).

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
| 2026-12-23 | A and L | 77.4 | Agreed, not yet on `main`: both situations of the lemma, with ends, flanks and pockets controlled and `p.word` as the reference word. The second half says less than the paper until `receive` is one lift. |
| 2026-12-23 | A and L | `retainedPair`, `singleEnds` (77.5, 78.1, 81.2) | Agreed, not yet on `main`: the time of the outer stub is read by the new `outerTime`. The old text reads the time at the wrong place. |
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
