# `fore_followed` in `SecondLine.lean`: a way that needs no estimate (paper only, first draft)

`fore_followed` is `disk_followed` for the word `foreWord p I`, which has three marks at the start: the tip of the stub, and weight 2 at the driver.
A shift of the field that vanishes on the curve does not give it: near the curve the shift does not vanish.

The way we propose uses two strict nodes.

1. Node 24.1, second part, holds for every legal circle word: the path up to its exit from a cap and the field in the double cap are
   jointly equivalent to the chordal pair of `o.word`.
2. Node 4.1, first part: two chordal words with no mark in the outer cap give jointly equivalent pairs.

So the fore word, restarted at a rational time `s > 0`, and the word with one mark have equivalent laws of (path to the exit, field in the cap),
and a null event of the second is a null event of the first. Countably many caps and times `s` cover the statement.
Restart and measurability are in the library: `clause_of_rest`, `ae_charts` (`Lib/N79_1FollowedTransfer`), `measurable_clauseQ`
(`Lib/N79_1FollowedRestart`); `ae_map_pair` is in `SecondLine.lean`.

Not checked: the restart of the fore word at time `s` as a legal `Opening`, and the times at which the path is at the unit circle.
