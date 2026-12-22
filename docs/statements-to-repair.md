# Statements that need repair

These statements were found defective by a statement audit. They are not proved, and they
should not be read as theorems of the paper until they are repaired.

- **REPAIR** (29): the statement as written has to be changed.
- **CHECK_SCOPE** (7): the statement asks for more than the source seems to give; its scope has to be checked.

"Resting on it" lists the nodes that use the statement, directly or through other nodes not yet proved.

## REPAIR

### 10.10 Moving the two cuts

`IGBlueprint.n10_10` in `IGBlueprint/S10Cuts.lean`

In the fourth clause, for `full = false`, the mask of the visible tests is asked to be almost everywhere equal to a measurable map, but nothing says that `T.accept` is a Borel set. The counterexample is an argument on paper.

Resting on it: 11.4, 12.2, 13.5, 14.1, 14.4.

### 11.3 Cutting an active terminal arc in either direction

`IGBlueprint.n11_3` in `IGBlueprint/S11Box.lean`

In the departures half, `BoxData.valid` asks only that the auxiliary point lies in the area of the box, so it may lie on the crosscut `F.box.w` itself; then no record is admitted and the conclusion fails. The counterexample is an argument on paper; the arrivals half is proved as written.

Resting on it: 11.4, 12.2, 13.5, 14.1, 14.4.

### 37.2 Two marked conical observations

`IGBlueprint.n37_2` in `IGBlueprint/S37Two.lean`

When the second ray is stopped at the seed, the observed past still contains the exit index of that ray, although nothing of the ray has been observed; the conclusion then fails. The counterexample is an argument on paper.

Resting on it: 29.10, 37.4, 74.0, 74.2, 74.3, 75.1, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 79.1, 80.1, 80.2, 80.3, 80.4, 80.5, 81.1, 81.2.

### 46.2 Conditional field at visits selected by two marked rays

`IGBlueprint.n46_2` in `IGBlueprint/S46Visits.lean`

The raw remainder can split an inseparable null pair, and changing `chosen` alone has no effect on the real field.

Resting on it: 29.10, 46.3, 53.1, 53.2, 53.3, 53.4, 53.5, 55.1, 56.1, 56.2, 56.4, 56.5, 56.6, 56.8, 56.10, 56.11, 56.12, 56.13, 56.14, 71.1, 71.2, 71.3, 71.4, 71.5, 71.6, 71.7, 72.0, 72.1, 72.3, 72.4, 72.5, 72.6, 72.7, 72.8, 72.9, 74.3, 76.6, 76.7, 76.8.

### 47.3 Continuations from late comparison tips

`IGBlueprint.n47_3` in `IGBlueprint/S47Tips.lean`

`HitProgram.retains` asks that the curve `Z` be simple, but a program with one test and no last angle can end at time zero; then `Z` is a single point and `Z.Simple` is false. The main step of the counterexample is checked in Lean; that the event has positive probability is an argument on paper.

Resting on it: 29.10, 47.4, 48.5, 50.1, 53.1, 53.2, 53.3, 53.4, 53.5, 55.1, 56.1, 56.2, 56.4, 56.5, 56.6, 56.8, 56.10, 56.11, 56.12, 56.13, 56.14, 59.1, 60.3, 60.4, 62.8, 63.1, 63.2, 63.3, 63.5, 63.7, 63.8, 63.9, 64.1, 64.2, 64.3, 64.4, 64.5, 64.6, 64.7, 64.8, 65.1, 65.2, 65.3, 65.4, 66.1, 66.2, 66.3, 67.1, 67.2, 68.1, 68.2, 68.3, 68.4, 69.1, 69.2, 69.3, 69.4, 70.1, 70.2, 71.1, 71.2, 71.3, 71.4, 71.5, 71.6, 71.7, 72.0, 72.1, 72.2, 72.3, 72.4, 72.5, 72.6, 72.7, 72.8, 72.9, 72.11, 74.3, 76.6, 76.7, 76.8.

### 51.4 Germ of the target for branchable profiles

`IGBlueprint.n51_4` in `IGBlueprint/S57Rooted.lean`

`Fusion.targetGerm` compares the two banks outside a ball of radius `r`, but takes one ball in the physical half-plane and the other in the chart of the cut, so the first exits differ. This is an argument on paper.

Resting on it: 29.10, 48.5, 50.1, 53.1, 53.2, 53.3, 53.4, 53.5, 55.1, 56.1, 56.2, 56.4, 56.5, 56.6, 56.8, 56.10, 56.11, 56.12, 56.13, 56.14, 57.2, 62.1, 62.2, 62.3, 62.5, 62.6, 62.7, 63.2, 63.3, 63.4, 63.5, 63.6, 63.7, 63.8, 63.9, 64.1, 64.2, 64.3, 64.4, 64.5, 64.6, 64.7, 64.8, 65.1, 65.2, 65.3, 65.4, 66.1, 66.2, 66.3, 67.1, 67.2, 68.1, 68.2, 68.3, 68.4, 69.1, 69.2, 69.3, 69.4, 70.1, 70.2, 71.1, 71.2, 71.3, 71.4, 71.5, 71.6, 71.7, 72.0, 72.1, 72.2, 72.3, 72.4, 72.5, 72.6, 72.7, 72.8, 72.9, 72.11, 74.3, 76.6, 76.7, 76.8.

### 70.1 Marked physical walks assembled across copies

`IGBlueprint.n70_1` in `IGBlueprint/S70Range.lean`

`HitProgram.limitAlong` asks for a simple curve in the disk, but for 4 < κ < 6 a program can return to the same point of the circle, and only its lift is simple. This is an argument on paper.

Resting on it: 70.2, 71.1, 71.2, 71.3, 71.4, 71.5, 71.6, 71.7, 72.1, 72.9.

### 71.1 Proper and plane duality, filling and reversal

`IGBlueprint.n71_1` in `IGBlueprint/S71Summary.lean`

The combined statement includes both the impossible `lowerProper` source identity and the reversed stopped order.

Resting on it: 71.2, 71.3, 71.4, 71.5, 71.6, 71.7, 72.1, 72.9.

### 71.3 Opposite side and zero letter at six

`IGBlueprint.n71_3` in `IGBlueprint/S71Summary.lean`

`oppositeBank` takes the right bank and the left bank shifted by one turn, which are more than a full turn apart; the opposite band lies between the left bank and the right bank shifted by one turn. This is checked in Lean, except that a line does not meet its own translate near the target.

Resting on it: none.

### 72.0 Conical bank germs without fusion

`IGBlueprint.n72_0` in `IGBlueprint/S72Cone.lean`

At κ = 8 the required cofinal contacts contradict the two disjoint initial frontier arcs.

Resting on it: 72.1, 72.8, 72.9.

### 72.1 Proper conical duality

`IGBlueprint.n72_1` in `IGBlueprint/S72Cone.lean`

Completed implies shape, so the statement has the same impossible contact requirement at κ = 8 as 72.0.

Resting on it: 72.9.

### 72.2 Local comparison of the conical radial path

`IGBlueprint.n72_2` in `IGBlueprint/S72Cone.lean`

For bare data the lone closing mark makes `spanAt` empty even at time zero, while in the no-fusion regime the statement requires that interval to be nonempty.

Resting on it: 72.0, 72.1, 72.5, 72.6, 72.7, 72.8, 72.9, 72.11.

### 75.0 First visits and the reciprocal driver

`IGBlueprint.n75_0` in `IGBlueprint/S75Winding.lean`

No law on the full space of evaluation functions makes the coordinate process a Brownian motion with almost surely continuous paths.

Resting on it: 29.10, 74.0, 74.2, 74.3, 75.1, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 76.9, 76.10, 77.0, 77.1, 81.1, 81.2, 81.3.

### 76.8 Failure of whole-plane reversal above eight

`IGBlueprint.n76_8` in `IGBlueprint/S76Limit.lean`

The third clause compares the two walls in the logarithmic plane, where reversal changes the sign of the sum of their heights at the unit circle, while the normalization of the field chooses the sheet; the means then differ. This is an argument on paper.

Resting on it: none.

### 76.9 Sign of the logarithmic singularity

`IGBlueprint.n76_9` in `IGBlueprint/S76Limit.lean`

The winding rate is right, but the tilt is asserted for every word of total 2−q, even one killed at launch.

Resting on it: 76.7.

### 77.0 Uniqueness at fixed winding statistics

`IGBlueprint.n77_0` in `IGBlueprint/S81Ends.lean`

The asserted canonical examples would satisfy an impossible resampling predicate.

Resting on it: 29.10, 74.0, 74.2, 74.3, 75.1, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.1.

### 77.1 Ordered classification for IV 5.1

`IGBlueprint.n77_1` in `IGBlueprint/S77Ordered.lean`

A canonical point mixture has a unique mixing law by its first-end statistic but cannot satisfy `OrderedResampling`.

Resting on it: 29.10, 74.0, 74.2, 74.3, 75.1, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8.

### 77.2 Exterior of a singly visited cut

`IGBlueprint.n77_2` in `IGBlueprint/S77Ordered.lean`

`OrderedResampling` requires a unique `Lens` structure, but adding 2π to its turn preserves every condition, so uniqueness is impossible.

Resting on it: 29.10, 74.0, 74.2, 74.3, 75.1, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 77.4, 77.5, 78.1, 78.2, 79.1, 80.1, 80.2, 80.3, 80.4, 80.5, 81.1, 81.2.

### 77.3 Support and equivalence of chordal traversals

`IGBlueprint.n77_3` in `IGBlueprint/S77Support.lean`

In the second clause the ribbon is chosen after the conditional law, and `Ribbon.valid` lets it be a cusp at both tips: uncountably many disjoint ribbons would then each have positive mass. In the third clause `IsOpen I` is meant in the sphere, so no curve lands there for the first time and the clause is empty.

Resting on it: 29.10, 74.0, 74.2, 74.3, 75.1, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 77.4, 77.5, 78.1, 78.2, 79.1, 80.1, 80.2, 80.3, 80.4, 80.5, 81.1, 81.2.

### 77.4 Constancy with fixed stubs and sector

`IGBlueprint.n77_4` in `IGBlueprint/S77Support.lean`

Coincident inner stub ends empty all ribbon tests, and a two-atom ordered pair with different turns in between then gives a nonconstant common bit.

Resting on it: 29.10, 74.0, 74.2, 74.3, 75.1, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 77.5, 78.1, 78.2, 79.1, 80.1, 80.2, 80.3, 80.4, 80.5, 81.1, 81.2.

### 77.5 Two retained ends suffice for common functions

`IGBlueprint.n77_5` in `IGBlueprint/S77Ordered.lean`

By 77.2 there is no ordered law, and the conclusion also tests only rational level pairs on the single-end restriction.

Resting on it: 29.10, 74.0, 74.2, 74.3, 75.1, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 78.1, 78.2, 79.1, 80.1, 80.2, 80.3, 80.4, 80.5, 81.1, 81.2.

### 78.1 Two observed outer continuations

`IGBlueprint.n78_1` in `IGBlueprint/S78Annulus.lean`

`OrderedResampling` is impossible by 77.2, and even with that repaired the chosen version of the disintegration may depend on the very datum tested.

Resting on it: 29.10, 74.0, 74.2, 74.3, 75.1, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 78.2, 79.1, 80.1, 80.2, 80.3, 80.4, 80.5, 81.1, 81.2.

### 78.2 Uniqueness of the annular crossing law

`IGBlueprint.n78_2` in `IGBlueprint/S78Annulus.lean`

The marked predicate omits compatibility of the two receivers, inherited heights and force access, uniqueness is asked for arbitrary supplied data, and the entrance order is not fixed when both ends of a chamber are common.

Resting on it: 29.10, 74.0, 74.2, 74.3, 75.1, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 79.1, 80.1, 80.2, 80.3, 80.4, 80.5, 81.1, 81.2.

### 79.1 The Gaussian annulus experiment

`IGBlueprint.n79_1` in `IGBlueprint/S79Gaussian.lean`

`Marked` permits receiver offsets incompatible with any ordered crossing, and then the asserted selected probability satisfying `twoRules` cannot exist.

Resting on it: 29.10, 74.0, 74.2, 74.3, 75.1, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 80.1, 80.2, 80.3, 80.4, 80.5, 81.1, 81.2.

### 80.2 A Gaussian slope

`IGBlueprint.n80_2` in `IGBlueprint/S80Clock.lean`

A free additive change to `rightBank` raises the mean circle test and lowers the predicted mean.

Resting on it: 29.10, 74.0, 74.2, 74.3, 75.1, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 80.3, 80.4, 80.5, 81.1, 81.2.

### 80.3 Uniform probability of matching

`IGBlueprint.n80_3` in `IGBlueprint/S80Clock.lean`

Incompatible receiver offsets can make the success probability exactly zero for arbitrarily large modulus.

Resting on it: 29.10, 74.0, 74.2, 74.3, 75.1, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 80.4, 80.5, 81.1, 81.2.

### 81.1 Two common winding statistics

`IGBlueprint.n81_1` in `IGBlueprint/S81Ends.lean`

`OrderedResampling` in the premise has no witness, including for the intended canonical examples.

Resting on it: 29.10, 74.0, 74.2, 74.3, 75.1, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 81.2.

### 81.2 Domination on two ends

`IGBlueprint.n81_2` in `IGBlueprint/S81Ends.lean`

`FixedEnds` contains `OrderedResampling`, so the two-end domination is never tested.

Resting on it: 29.10, 74.0, 74.2, 74.3, 75.1, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1.

### 81.3 The completed tail with a winding integer

`IGBlueprint.n81_3` in `IGBlueprint/S81Ends.lean`

`CircleBrownian` requires almost sure continuity on the full real-indexed evaluation space, which no probability law satisfies.

Resting on it: 29.10, 74.0, 74.2, 74.3, 75.1, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1.

## CHECK_SCOPE

### 72.8 Locality of the full proper conical banks

`IGBlueprint.n72_8` in `IGBlueprint/S72Collision.lean`

The exit uses the negative of the physical projection while the conditioning window for the field is unchanged, and the choice `bankGraph` lacks a witness clause.

Resting on it: 72.1, 72.9.

### 72.9 Proper-domain counterexamples at eight

`IGBlueprint.n72_9` in `IGBlueprint/S72Threshold.lean`

The test at r = 2P invokes a global pullback with no witness, and the endpoint case also synchronizes the two parametrizations.

Resting on it: none.

### 72.11 Threshold on an old outer bank

`IGBlueprint.n72_11` in `IGBlueprint/S72Threshold.lean`

`bankPass` uses an impression in the entire trace instead of a specified access up to swallowing, and comparison validity lacks a chart and force transport test.

Resting on it: none.

### 76.2 Equal lengths at repeated visits

`IGBlueprint.n76_2` in `IGBlueprint/S76Quantum.lean`

Besides the conditional seam equality, the statement requires existence of resolutions and positive finite strip readings for every pullback before assuming diffuse length limits.

Resting on it: none.

### 80.1 Annular clock and regular cuts

`IGBlueprint.n80_1` in `IGBlueprint/S80Clock.lean`

The modulus estimates are recognizable, but the regular-cut claim uses `unselectedGrowth` for arbitrary marked right-bank data without an experiment witness.

Resting on it: 29.10, 74.0, 74.2, 74.3, 75.1, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 80.2, 80.3, 80.4, 80.5, 81.1, 81.2.

### 80.4 Removing the matching condition

`IGBlueprint.n80_4` in `IGBlueprint/S80Entrance.lean`

`GaussianSteps` evaluates a Brownian measure chosen by an impossible predicate, so the finite-dimensional representation has no specified reference law.

Resting on it: 29.10, 74.0, 74.2, 74.3, 75.1, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 80.5, 81.1, 81.2.

### 80.5 Initial domination at a fixed outer observation

`IGBlueprint.n80_5` in `IGBlueprint/S80Entrance.lean`

The entrance assumption does not link the fixed outer boundary mean to the annular data, allows an empty law and inherits the invalid `GaussianSteps` choice.

Resting on it: 29.10, 74.0, 74.2, 74.3, 75.1, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 81.1, 81.2.
