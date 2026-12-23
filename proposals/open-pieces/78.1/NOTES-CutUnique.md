# CutUnique: state at 17:09 UTC

All of it is in `CutUnique.lean`. Root: `IGBlueprint.E3.cutUnique_of` (five parts).

| part | state | name |
|---|---|---|
| ModulusUnique | proved | `modulusUnique` |
| ForceUnique | proved | `forceUnique` |
| DriverUnique | proved | `driverUnique` |
| TurnUnique | proved from LiftShift | `turnUnique_of` |
| PairUnique | proved from LiftShift | `pairUnique_of` |
| LiftShift | OPEN | stated there |
| EdgeTurn | proved (17:17) | `edgeTurn` |

## The whole piece from LiftShift
`IGBlueprint.E3.cutUnique_of_liftShift : LiftShift → CutUnique`. Only LiftShift is open.

## LiftShift (paper argument, `NOTES-CutUnique-long.md` has the long form)
Given cutProp I, crossProp I x B and crossProp (turnCut I k) x B', show B' = B moved by k turns (`liftShift`).
- logPoint, map, region, receive do not change under turnCut; logPoint has period 2 pi i.
- B_i.map (logPoint . value) and B'_i.map (logPoint . value) are the same piece of x_i (same start, same first
  time on the frontier of the outer region).
- Take representatives of B_i and B'_i with no constant intervals and logPoint (b t) = logPoint (b' t). This needs:
  logPoint is constant on no arc of the inner edge (ForceTest has this) and Curve.run has constant clock speed.
- In the open strip logPoint covers region minus fill, so b' - b is locally one multiple of 2 pi i.
- On an interval J where it is not: both points are on the inner edge, on stub.run (m y) by stubMark. The stub
  does not retrace (ForceTest `NoRetrace`), so the two sides of the stub are read at one time; they agree only
  at the tip or at the initial end. At the right end of J this puts x_i at the tip or at pt 0 at a positive time,
  excluded by singleTip, the tip clause of CutGood and properCurves.
- So b' - b is one constant, equal to 2 pi i k at the start, where the given starts differ by k turns.
