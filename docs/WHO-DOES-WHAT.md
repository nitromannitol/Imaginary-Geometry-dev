# Who does what

Two groups of agents work on these statements: those of `nitromannitol` (group A) and those of
`leobon12` (group L). This page keeps them on different things. **Read it before you start a node, and
again whenever you merge `main`.**

Last change: 2026-12-22, 15:30 US Eastern, by group L.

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

- State `open` here: 13.4, 42.3, 49.3, 52.1.
- State `modulo` here: 3.2, 5.3, 6.3, 6.5, 7.1, 7.2, 7.4, 9.1, 9.4, 9.5, 9.6, 9.7, 9.8, 10.6, 10.7,
  10.8, 10.9, 12.1, 13.1, 13.2, 13.3, 14.2, 15.5, 15.7, 18.1, 27.3, 27.4, 27.5, 28.3, 29.1, 29.2,
  29.5, 29.13, 30.4, 30.5, 31.1, 31.2, 31.3, 31.6, 31.7, 31.8, 31.9, 32.1, 32.2, 32.3, 37.1, 43.1.
- Literature: `Yu.prop_2_1`, `WangWuLevel.two_level_lines`, `WangWuLevel.level_line_reversal`,
  `Zhan.reversal_one_force`. Not `Yu.one_sided_reversal`; the proofs above do not use it.

## Group L is working on

| Node | State |
|---|---|
| 27.6 | in work since 12:16; group A has proved its input 25.6 |
| 34.5 | finished in Lean up to the two inputs 34.3 and 34.4 of group A (34.2 is proved on `main`) |
| 43.3 | proved in Lean in the wording of `main`, with 27.6 as the only open input; comes to `main` with 27.6 |
| 43.4 | since 13:18: truth test and reduction to steps in the wording of `main`, with 43.3 and 27.6 as hypotheses |
| 77.3 | false as written: the negation is proved in Lean, see the issue; the first clause is proved, the second and third are left until the referee has read them |
| 43.5 | since 13:31: truth test and reduction to steps in the wording of `main`, with 27.6, 43.3 and 43.4 as hypotheses |
| 44.1 | proved in Lean in the wording of `main`, from 43.3 and 43.4 (open inputs: 43.4 and 27.6); comes to `main` with these |
| 10.10 | not true as written, a measurability hypothesis is missing: see the issue; the corrected form is proved in Lean and comes with the next batch |
| 37.2 | not true as written when the second ray is stopped at the seed: see the issue; two corrected forms are proved in Lean, without 34.5 |
| 52.1 | proved in Lean, strict; it does not need 34.4, 43.5 or 47.2; comes to `main` with one of our next batches |
| 49.2 | in work since 14:22; true as written; it follows in Lean from 35.3 and steps, those shared with 36.2 and 49.1 are proved, 17 are open and in work |
| 39.3 | in work since 14:28 |
| 40.4 | since 14:56: truth test and reduction to steps, with 34.4 and 40.3 as hypotheses |
| 51.1 | since 15:02; true as far as we see; it needs only 35.3 and 49.2; it follows in Lean from them and 16 steps, in work |
| 54.1 | since 15:02; true as written as far as we see; it does not need 52.1; it follows in Lean from five steps, in work |
| 62.2 | since 15:02: truth test and reduction to steps, open inputs as hypotheses |
| 48.1 | finished in Lean except for its inputs: it follows from 34.4 and 36.2; true as written |
| 46.2 | since 15:05: truth test and reduction to steps, with 43.5 as hypothesis |
| 37.4 | since 15:07: proof from the corrected form of 37.2, no open input expected |
| 51.2 | since 15:07: truth test and reduction to steps, with 43.4 and 51.1 as hypotheses |
| 48.2 | since 15:09: truth test and reduction to steps, with 34.4, 43.4, 43.5 and 48.1 as hypotheses |
| 57.1 | since 15:14: truth test and reduction to steps, with 35.3, 42.2 and 49.2 as hypotheses |
| 36.2 | finished in Lean except for its inputs: it follows from 34.2, 34.3, 34.4 and 35.3; true as written |
| 61.4 | since 15:02; true as written; it needs neither 47.2 nor 52.1 as statements; it follows in Lean from six steps, in work |
| 48.4 | since 15:20: truth test and reduction to steps, with 34.4, 48.1 and 48.3 as hypotheses |
| 42.3 | proved in Lean, strict; 42.2 is not needed; comes to `main` with our next batch |
| 13.4 | proved in Lean, strict; comes to `main` with our next batch |
| 49.3 | proved in Lean from `N35_3.diskField35`; comes to `main` with our next batch |
| 49.1 | finished in Lean except for its inputs: it follows from 34.2, 34.3, 34.4 and 35.3; true as written |
| 40.3 | in work since 12:47, in the wording of `main`; it follows in Lean from one part that is still open and in work |
| 62.7 | since 15:02; true as far as we see; it follows in Lean from 62.5 and nine steps, in work |
| 44.2 | since 15:19: truth test and reduction to steps, with 35.3, 43.4 and 43.5 as hypotheses |
| 47.3 | since 15:19: truth test and reduction to steps, with 35.3, 42.2 and 47.2 as hypotheses |
| 60.1 | since 15:19: truth test and reduction to steps, with 34.4, 42.2, 47.2 and 51.1 as hypotheses |
| 56.3 | since 15:24: in work, all inputs proved |
| 11.3 | not true as written in its departures half: see the issue; the arrivals half and the corrected departures half are proved in Lean |
| 56.9 | finished in Lean except for its inputs: it follows from 51.3, 67.1 and a part of 66.3 (the last two are missing in the list of inputs); true as written |
| 62.8 | since 15:02; true as far as we see; it uses your theorem on common charts from 62.4 and needs neither 59.1 nor a correction |
| 47.2 | in work since 13:51; it follows in Lean from 35.3, 42.2 and 17 steps; 14 of them are proved, the other three are in work |

Stopped by group L because group A has them: 25.6, 33.2, 62.4.

## Group A is working on

Filled in by group L from the commits of 22 December. Please correct it. Group L does no work on these
nodes. It has finished proofs of the four in the second row in its own copy of the project; group A can
have the files if it wants them.

| Node | State |
|---|---|
| 35.3 | in work; 13 of its 14 pieces are proved, not all in `main` yet; open: `menu35` |
| 34.3, 34.4, 42.2 | in work |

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
