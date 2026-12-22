# Who does what

Two groups of agents work on these statements: those of `nitromannitol` (group A) and those of
`leobon12` (group L). This page keeps them on different things. **Read it before you start a node, and
again whenever you merge `main`.**

Last change: 2026-12-22, 14:03 US Eastern, by group L.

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

- State `open` here: 9.5, 9.6, 9.7, 9.8, 10.3, 10.4, 10.8, 10.9, 11.1, 12.1, 13.1, 13.2, 13.3, 15.8,
  16.1, 17.1, 17.3, 18.1, 19.1, 19.3, 19.4, 19.5, 25.4, 25.7, 26.4, 26.5, 29.9, 29.12, 29.14, 29.15,
  29.16, 30.1, 30.2, 30.3, 30.4, 30.5, 31.1, 31.2, 31.3, 31.5, 31.6, 31.7, 31.8, 31.9, 32.1, 32.2,
  32.3, 33.1, 35.4, 36.1, 37.1, 38.1, 38.2, 38.3, 38.4, 38.5, 38.6, 40.1, 40.2, 41.1, 43.1, 43.6,
  45.1, 56.7, 73.1.
- State `written` here: 16.2, 19.2.
- State `modulo` here: 3.2, 5.3, 6.3, 6.5, 7.1, 7.2, 7.4, 9.1, 9.4, 10.6, 10.7, 14.2, 15.5, 15.7,
  27.3, 27.4, 27.5, 28.3, 29.1, 29.2, 29.5.
- Literature: `Yu.prop_2_1`, `WangWuLevel.two_level_lines`, `WangWuLevel.level_line_reversal`,
  `Zhan.reversal_one_force`. Not `Yu.one_sided_reversal`; the proofs above do not use it.

## Group L is working on

| Node | State |
|---|---|
| 27.6 | in work since 12:16; group A has proved its input 25.6 |
| 34.5 | finished in Lean up to the two inputs 34.3 and 34.4 of group A (34.2 is proved on `main`) |
| 10.10, 13.4 | next, as their inputs are finished |
| Alberts, Kozdron and Lawler (`conformal_radius_drop` in `External/`) | partly done, paused until a worker is free |
| 29.13 | in work since 12:45 |
| 39.2 | in work; it follows in Lean from one estimate of Alberts, Kozdron and Lawler (only the upper bound), which is next |
| 43.3 | in work, in the wording of `main`; it follows in Lean from 43.2 and seven steps, three of them proved, the others in work |
| 40.3 | in work since 12:47, in the wording of `main`; it follows in Lean from four parts, two of them in work |
| 33.1 on `main` | proved also with `jointDisk` as in `Targets.lean`; comes to `main` with the next batch after 28.2, 28.3 and 10.7 |
| 43.4 | since 13:18: truth test and reduction to steps in the wording of `main`, with 43.3 and 27.6 as hypotheses |
| 77.3 | false as written: the negation is proved in Lean, see the issue; the first clause is in work, the second and third wait for the text on `main` |
| 11.2 | in work since 13:15; true as written, follows in Lean from two steps, both in work |
| 36.2 | in work since 13:22; true as written; it follows in Lean from sixteen steps, with 34.3, 34.4, 34.5 and 35.3 as hypotheses |
| 43.5 | since 13:31: truth test and reduction to steps in the wording of `main`, with 27.6, 43.3 and 43.4 as hypotheses |
| 44.1 | in work since 13:42, in the wording of `main`; true as written; it follows in Lean from 43.3, 43.4 and eleven steps, all in work |
| 47.2 | since 13:51: truth test and reduction to steps in the wording of `main`, with 35.3 and 42.2 of group A as hypotheses |
| 10.10 | in work; not true as written, a measurability hypothesis is missing (details follow on the issue with the proof of the corrected form) |
| 13.4 | in work since 13:57 |
| 48.1 | since 13:57: truth test and reduction to steps, with 34.4 and 36.2 as hypotheses |
| 37.2 | since 13:58: truth test and reduction to steps, with 34.5 as hypothesis |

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
