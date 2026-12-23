# Statements that need repair

These statements were found defective by a statement audit. They are not proved, and they
should not be read as theorems of the paper until they are repaired.

Eight statements are not proved, not needed for Imaginary Geometry II to IV: 69.2, 69.3, 69.4, 70.1,
76.2, 76.3, 76.4 and 76.5. No other statement needs them, and both groups took them out of the goals
on 23 December 2026.

- **REPAIR** (14): the statement as written has to be changed.
- **CHECK_SCOPE** (0): the statement asks for more than the source seems to give; its scope has to be checked.

"Resting on it" lists the nodes that use the statement, directly or through other nodes not yet proved.

## REPAIR

### 71.1 Proper and plane duality, filling and reversal

`IGBlueprint.n71_1` in `IGBlueprint/S71Summary.lean`

The two faults named here earlier (`lowerProper`, the stopped order) were repaired on 22 December. The statement has not been read again since. 68.4, which it uses, is proved.

Resting on it: 71.2, 72.1, 72.9.

### 77.1 Ordered classification for IV 5.1

`IGBlueprint.n77_1` in `IGBlueprint/S77Ordered.lean`

The fault was in `OrderedResampling`, which is now repaired. Group L has a Lean proof from 77.0 and 81.1 with the new definition.

Resting on it: 74.0, 74.2, 74.3, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8.

### 77.4 Constancy with fixed stubs and sector

`IGBlueprint.n77_4` in `IGBlueprint/S77Support.lean`

The reference laws of both paths use the word `bare`, but one of them has the word `p.word`, the ends and flanks of the ribbons need not be full, the pockets of the second path inside the stubs are not controlled, and only one of the two situations of the lemma is stated.

Resting on it: 74.0, 74.2, 74.3, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 77.5, 78.1, 78.2, 79.1, 80.1, 80.2, 80.3, 80.4, 80.5, 81.1, 81.2.

### 77.5 Two retained ends suffice for common functions

`IGBlueprint.n77_5` in `IGBlueprint/S77Ordered.lean`

`retainedPair` and `singleEnds` read the time of the outer tip at the place of another point; both groups agreed on the corrected text (`outerTime`), which comes with our next round.

Resting on it: 74.0, 74.2, 74.3, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 78.1, 78.2, 79.1, 80.1, 80.2, 80.3, 80.4, 80.5, 81.1, 81.2.

### 78.1 Two observed outer continuations

`IGBlueprint.n78_1` in `IGBlueprint/S78Annulus.lean`

`gaussianAfter`, on which `observationKernel` rests, takes the derivative of the chart at a boundary point, where it need not exist, and the chosen version of the disintegration may depend on the very datum tested.

Resting on it: 74.0, 74.2, 74.3, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 78.2, 79.1, 80.1, 80.2, 80.3, 80.4, 80.5, 81.1, 81.2.

### 78.2 Uniqueness of the annular crossing law

`IGBlueprint.n78_2` in `IGBlueprint/S78Annulus.lean`

The marked predicate omits compatibility of the two receivers, inherited heights and force access, uniqueness is asked for arbitrary supplied data, and the entrance order is not fixed when both ends of a chamber are common.

Resting on it: 74.0, 74.2, 74.3, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 79.1, 80.1, 80.2, 80.3, 80.4, 80.5, 81.1, 81.2.

### 79.1 The Gaussian annulus experiment

`IGBlueprint.n79_1` in `IGBlueprint/S79Gaussian.lean`

`AnnularCut.physicalMean` in S79GaussianData has the term γ·(height modulo 2π) where the paper has γ·height without a jump, so `twoGraphs` and `grows` have no witness and `experiment`, `successProbability` and `growthLaw` are arbitrary. Also `Marked` permits receiver offsets that no ordered crossing meets. The main fault is in `graphAt`: its law clause cannot be met. It asks that the field of the strip, read in a small disc, has the law of the zero-boundary field of that disc plus a function, but the variances differ, so `twoGraphs` has no provable witness. `graphAt` also uses the seed with a cone at the starting point, where the field of the strip is regular, and it fixes the angle only modulo 2π (on paper, two readers; no Lean disproof).

Resting on it: 74.0, 74.2, 74.3, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 80.1, 80.2, 80.3, 80.4, 80.5, 81.1, 81.2.

### 80.1 Annular clock and regular cuts

`IGBlueprint.n80_1` in `IGBlueprint/S80Clock.lean`

For a boundary value whose mean does not jump at the force mark (radius twice the critical height), `growthCut` and `grows` leave the place of the new force mark free, so the third clause, that the marks are separated, cannot be proved.

Resting on it: 74.0, 74.2, 74.3, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 80.2, 80.3, 80.4, 80.5, 81.1, 81.2.

### 80.2 A Gaussian slope

`IGBlueprint.n80_2` in `IGBlueprint/S80Clock.lean`

It uses `experiment` and `growthLaw`, which are arbitrary because of the jump in `physicalMean` (see 79.1); `diskMean` in S80ClockData asks for a limit at `cis y` for all real y, which no function meets; the right bank is not tied to the outer boundary data.

Resting on it: 74.0, 74.2, 74.3, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 80.3, 80.4, 80.5, 81.1, 81.2.

### 80.3 Uniform probability of matching

`IGBlueprint.n80_3` in `IGBlueprint/S80Clock.lean`

Incompatible receiver offsets can make the success probability exactly zero for arbitrarily large modulus.

Resting on it: 74.0, 74.2, 74.3, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 80.4, 80.5, 81.1, 81.2.

### 80.4 Removing the matching condition

`IGBlueprint.n80_4` in `IGBlueprint/S80Entrance.lean`

`successProbability` and `growthLaw` are arbitrary because of the jump in `physicalMean` (see 79.1); `gaussianSteps` chooses its reference measure by a condition that no measure meets; the statement needs a large first modulus.

Resting on it: 74.0, 74.2, 74.3, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 80.5, 81.1, 81.2.

### 80.5 Initial domination at a fixed outer observation

`IGBlueprint.n80_5` in `IGBlueprint/S80Entrance.lean`

It inherits the faults of 80.4, `diskMean` has no witness, `diskFieldAtZero` has a term χ·arg z too much, and the hypotheses do not say that the steps come from `selectedTransitions`.

Resting on it: 74.0, 74.2, 74.3, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 81.1, 81.2.

### 81.1 Two common winding statistics

`IGBlueprint.n81_1` in `IGBlueprint/S81Ends.lean`

The fault was in `OrderedResampling`, which is now repaired. The statement has not been read again since.

Resting on it: 74.0, 74.2, 74.3, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 81.2.

### 81.2 Domination on two ends

`IGBlueprint.n81_2` in `IGBlueprint/S81Ends.lean`

The fault was in `OrderedResampling`, on which `fixedEnds` rests; it is now repaired. The statement has not been read again since.

Resting on it: 74.0, 74.2, 74.3, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1.
