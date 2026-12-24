# `side_lower` (node 78.1), partly proved

File: `SideLower.lean`, over `IGBlueprint/QScratch/HeldMean.lean` of branch `team/w3`.
It was compiled without errors on the words before the last change of `Pocket` (which it does not use). Open are only about twenty inner steps of `L`.
Two readers have read the theorem as true, for every `HeldPath` and both values of `second`.

**Proved:** `G_le`, `G_ge`, `R` and the final step.

**Open:** only `L`, the two lines which bound the chamber, cut into `G_up`, `G_down`, `CELLX`, `SEG`, `GEN` and the inputs of the two cases.
These inner statements are ours alone and may be changed; not all of them have been read by a second person.

Ideas:

1. `G_up`: `upSet r` is connected and meets neither line, so if one point of it lies in the gap, all of it lies below `q`; but on a vertical line high points are above both.
2. `CELLX`: the common part of the two lines is one final ray; a point inside this ray has a neighbourhood free of the gap, so only its first point can be on the boundary.
3. `GEN`: in a terminal chamber `D.leave` lies inside the edge arc between the ends of the two pieces. So `f` and `g` are the two pieces continued along the edge to `D.leave` and only then to the right (that is `SEG`). The lines `extPath` without this step miss `D.leave`.
4. The case `second = false`: the parts of `A` before its last cut point `v` do not matter. Let `v` be the contact of `A` with the base nearest to the driver (`nearestBase`), `a` = `A` up to `v`, `c` = `A` from `v` on. Then `c` meets no base point between driver and `v`, and `a` together with the base from `v` to the force encloses a bounded region which `c` cannot enter, since `c` ends on the far edge and `A` is simple. So the base just above `v`, the force and all of `a` without `v` lie above the line of the second piece. The same with the shift by `-1` and `u` from below. A component `U` of the strip minus the two pieces with `U ⊆ pt '' I.gap A second` meets neither `a` nor its counterpart, because the gap is off the full lines; a component which is not between the two lines would contain points of one of them. So `U` lies between the two lines.
5. That `A` and its shift by `2πi` have no common arc has to be derived from the hypothesis (`a ≤ a' ≤ a + 1` and not `sharedAny`).

Library: `N77_4DeformGap`, `N77_4DeformCurve`, `N77_4DeformSqueeze` (`uc`, `extPath`, `Cross`, `Cross.properLine`), `N29_5FinOrd`, `N29_5FinCell` (`exists_cell`), `N29_5FinBank`, `N42_1JoinGeometry`.
`chartTurn_exists` for every ordered pair is false: do not use it.
