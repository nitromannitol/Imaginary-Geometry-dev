# 79.1: pieces that nobody of group A has begun (23 December 2026)

Not for main. The branch is main (653a479c) with 43 new files in `IGBlueprint/Lib`, exactly the ones the four root
files below import. The modules have no `sorry`. The four files carry the definitions of block Q (version 2) in their
own text; import none of them.

| piece | file, line | what it says | evidence for the file |
|---|---|---|---|
| `follows_edge` | Lines79.lean l.3914 | where the reference line meets the left edge it runs along an edge line of the field started at a rational height (or at the tip) | compiled, no error; 8 `sorry`: this one, those named below, and the texts of 78.1 and 78.2 |
| `LawCode` | Measurable79.lean l.1006 | the field law of a marked, separated, matched cut is a probability and depends measurably on the cut | compiled, no error, standard axioms |
| `CutLocal` | Markov79.lean l.806 | that the grown cut lies in `B` and leaves given discs in its window is read off the field outside the discs | compiled by its author, standard axioms; a second compile of this exact text is still to come |
| `CutMean` | Markov79.lean l.830 | the harmonic part of the field off the grown cut has the mean of the grown cut | the same |
| `GrowGrow` | Transport79.lean l.2028 | deterministic: a later cut of `I` is a cut of the earlier cut `J` | compiled, no error, standard axioms |
| `CrossCarries` | Transport79.lean l.2039 | the crossing event of `I` is the crossing event of `J` under the conditional law | the same |

`CutLocal`, `CutMean` (with `DiscMarkov`, which is ours) were read by a second person on paper: true as worded.
The other four have had no separate second reading. Please test each statement first in the three ranges `q ≤ 2`,
`2 < q ≤ 8/3`, `8/3 < q < 4`; if one is false, tell us and stop there.

Remarks of the reader
- `CutLocal`: `J` is determined by the field (the modulus fixes the time, `grownAlong` and `I.separated` fix driver, lift
  and force), but the proof needs that the line in `follows` is almost surely unique.
- `CutMean`: the outer edges of `J` and `I` give the same physical boundary values (same chart of the disk, equal turns,
  `rightHeight + γ·y` is 2π-periodic). On the inner side the lift is fixed by `J.driver` = the tip of `A`, not `A + 2πi`.
- `LawCode`: Borel versions of `logPoint`, `diskLift`, `diskTurn` in (cut, point) are being written for `GraphBorel`; use
  that module when it is pushed.

Begun by us, please leave: in Lines79.lean `disk_followed`, `line_reference_second`, `lines_nested`; `prefix_driven` is
proved in a module of its own; `plane_graph` is node 28.3 and closes when block Q is on main. Also `DiscMarkov`,
`GraphBorel`, `GrowNull`, and the remainder of the line in the grown cut (`Remainder` in Transport79.lean).

# State after the comments of 12:14 UTC (23 December)

- `Lines79.lean` now stands on the whole agreed head of block Q (version 2): `follows` with `2ε < π`, `stubMark`,
  `growthMeasurable`. The statements of `disk_followed`, `follows_edge`, `ref_follows`, `line_reference_second`,
  `lines_nested`, `prefix_driven` and `tip_lineBefore` are word for word the old ones.
- Proved by group L: `LawCode`, `GrowGrow`, and `CutLocal` from `NestedStep`, `DrivenStep`, `NearStep`; `NearStep`, `CutMean` and
  `follows_edge` are theirs. We have stopped `CutLocal`. `CrossCarries` is ours and in work.
- **`Cross79.lean` (new):** `crossCarries_of_three` derives `CrossCarries` for good `p` from `linesGiven`, `OrderedLines` and
  `RemainderFull p b` for the two lines `b`; compiled, no error, standard axioms. `OrderedLines` (l.2105) is the piece offered to you
  in issue 1; `RemainderFull` (l.2092) is ours, both lines, and in work.
- For `NestedStep`: `lines_nested` (l.4030) is proved here in a file that needs more modules than this branch has; it
  comes with block Q. For `DrivenStep`: `lines_driven` (l.4243), proved from `disk_followed` (ours, in work), `follows_edge`,
  `prefix_driven` and 28.3.
- `DiscMarkov` is proved.
- `tipRead_of_marked` (end of `Lines79.lean`): `marked` gives the hypothesis `ht : TipRead I` of the theorems there, so it need not be
  carried on. `lines_driven_of_marked` is `lines_driven` without it, in the form of `DrivenLines` for good `p`.

# The reference line is a line of the field

Yes, our proof gives it, and it is begun, so please wait for it: `LineExists` and `Merge` come from Lines79.lean.
- `ref_line` (l.2585, proved): almost surely the radial path, read back in the strip and stopped at the level `x`, is a
  curve `RefLine I x r A`, for every `x` in `(0, I.modulus)`.
- `ref_follows` (l.3925): under the coupling of the radial path with the field, this curve satisfies `follows`. It is
  derived from `follows_inside` (proved from `disk_followed`) and `follows_edge`.
- `line_reference_first` (l.3964) puts this under the law of the field of the cut by absolute continuity.
- **`tip_lineBefore` (l.4456), the theorem with a name for you:** for almost every pair of radial path and field, for each
  level `x` in `(0, I.modulus)`, the radial tip lifted to the strip and stopped at any time `u` up to the first time at
  the level `x` satisfies `I.lineBefore` (if the tip is in the open strip at `u`) and is `Driven`, for every field of the
  cut with the given collar part. Compiled; it has no `sorry` of its own and rests on `ref_follows` (so on `disk_followed`
  and `follows_edge`), on `prefix_driven` and on 28.3. Please use it in these words.
`linesGiven` stays a theorem with a name beside 79.1, for every marked and separated cut.
