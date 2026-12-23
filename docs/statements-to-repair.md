# Statements that need repair

These statements were found defective by a statement audit. They are not proved, and they
should not be read as theorems of the paper until they are repaired.

- **REPAIR** (18): the statement as written has to be changed.
- **CHECK_SCOPE** (4): the statement asks for more than the source seems to give; its scope has to be checked.

"Resting on it" lists the nodes that use the statement, directly or through other nodes not yet proved.

## REPAIR

### 71.1 Proper and plane duality, filling and reversal

`IGBlueprint.n71_1` in `IGBlueprint/S71Summary.lean`

The combined statement includes both the impossible `lowerProper` source identity and the reversed stopped order.

Resting on it: 71.2, 71.3, 71.4, 71.5, 71.6, 71.7, 72.1, 72.9.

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

### 77.0 Uniqueness at fixed winding statistics

`IGBlueprint.n77_0` in `IGBlueprint/S81Ends.lean`

The asserted canonical examples would satisfy an impossible resampling predicate.

Resting on it: 29.10, 74.0, 74.2, 74.3, 75.1, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.1.

### 77.1 Ordered classification for IV 5.1

`IGBlueprint.n77_1` in `IGBlueprint/S77Ordered.lean`

A canonical point mixture has a unique mixing law by its first-end statistic but cannot satisfy `OrderedResampling`.

Resting on it: 29.10, 74.0, 74.2, 74.3, 75.1, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8.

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

`gaussianAfter`, on which `observationKernel` rests, takes the derivative of the chart at a boundary point, where it need not exist, and the chosen version of the disintegration may depend on the very datum tested.

Resting on it: 29.10, 74.0, 74.2, 74.3, 75.1, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 78.2, 79.1, 80.1, 80.2, 80.3, 80.4, 80.5, 81.1, 81.2.

### 78.2 Uniqueness of the annular crossing law

`IGBlueprint.n78_2` in `IGBlueprint/S78Annulus.lean`

The marked predicate omits compatibility of the two receivers, inherited heights and force access, uniqueness is asked for arbitrary supplied data, and the entrance order is not fixed when both ends of a chamber are common.

Resting on it: 29.10, 74.0, 74.2, 74.3, 75.1, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 79.1, 80.1, 80.2, 80.3, 80.4, 80.5, 81.1, 81.2.

### 79.1 The Gaussian annulus experiment

`IGBlueprint.n79_1` in `IGBlueprint/S79Gaussian.lean`

`AnnularCut.physicalMean` in S79GaussianData has the term γ·(height modulo 2π) where the paper has γ·height without a jump, so `twoGraphs` and `grows` have no witness and `experiment`, `successProbability` and `growthLaw` are arbitrary. Also `Marked` permits receiver offsets that no ordered crossing meets.

Resting on it: 29.10, 74.0, 74.2, 74.3, 75.1, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 80.1, 80.2, 80.3, 80.4, 80.5, 81.1, 81.2.

### 80.1 Annular clock and regular cuts

`IGBlueprint.n80_1` in `IGBlueprint/S80Clock.lean`

For a boundary value whose mean does not jump at the force mark (radius twice the critical height), `growthCut` and `grows` leave the place of the new force mark free, so the third clause, that the marks are separated, cannot be proved.

Resting on it: 29.10, 74.0, 74.2, 74.3, 75.1, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 80.2, 80.3, 80.4, 80.5, 81.1, 81.2.

### 80.2 A Gaussian slope

`IGBlueprint.n80_2` in `IGBlueprint/S80Clock.lean`

It uses `experiment` and `growthLaw`, which are arbitrary because of the jump in `physicalMean` (see 79.1); `diskMean` in S80ClockData asks for a limit at `cis y` for all real y, which no function meets; the right bank is not tied to the outer boundary data.

Resting on it: 29.10, 74.0, 74.2, 74.3, 75.1, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 80.3, 80.4, 80.5, 81.1, 81.2.

### 80.3 Uniform probability of matching

`IGBlueprint.n80_3` in `IGBlueprint/S80Clock.lean`

Incompatible receiver offsets can make the success probability exactly zero for arbitrarily large modulus.

Resting on it: 29.10, 74.0, 74.2, 74.3, 75.1, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 80.4, 80.5, 81.1, 81.2.

### 80.4 Removing the matching condition

`IGBlueprint.n80_4` in `IGBlueprint/S80Entrance.lean`

`successProbability` and `growthLaw` are arbitrary because of the jump in `physicalMean` (see 79.1); `gaussianSteps` chooses its reference measure by a condition that no measure meets; the statement needs a large first modulus.

Resting on it: 29.10, 74.0, 74.2, 74.3, 75.1, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 80.5, 81.1, 81.2.

### 80.5 Initial domination at a fixed outer observation

`IGBlueprint.n80_5` in `IGBlueprint/S80Entrance.lean`

It inherits the faults of 80.4, `diskMean` has no witness, `diskFieldAtZero` has a term χ·arg z too much, and the hypotheses do not say that the steps come from `selectedTransitions`.

Resting on it: 29.10, 74.0, 74.2, 74.3, 75.1, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 81.1, 81.2.

### 81.1 Two common winding statistics

`IGBlueprint.n81_1` in `IGBlueprint/S81Ends.lean`

`OrderedResampling` in the premise has no witness, including for the intended canonical examples.

Resting on it: 29.10, 74.0, 74.2, 74.3, 75.1, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 81.2.

### 81.2 Domination on two ends

`IGBlueprint.n81_2` in `IGBlueprint/S81Ends.lean`

`FixedEnds` contains `OrderedResampling`, so the two-end domination is never tested.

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
