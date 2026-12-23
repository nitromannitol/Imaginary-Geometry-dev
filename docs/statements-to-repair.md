# Statements that need repair

These statements were found defective by a statement audit. They are not proved, and they
should not be read as theorems of the paper until they are repaired.

Eight statements are not proved, not needed for Imaginary Geometry II to IV: 69.2, 69.3, 69.4, 70.1,
76.2, 76.3, 76.4 and 76.5. No other statement needs them, and both groups took them out of the goals
on 23 December 2026.

- **REPAIR** (20): the statement as written has to be changed.
- **CHECK_SCOPE** (4): the statement asks for more than the source seems to give; its scope has to be checked.

"Resting on it" lists the nodes that use the statement, directly or through other nodes not yet proved.

## REPAIR

### 68.4 Topological noncrossing of the filling

`IGBlueprint.n68_4` in `IGBlueprint/S68Order.lean`

Nothing in `jordanFilling` fixes the order inside a fused cell: at κ = 6 the loops of all fused cells can be turned round without changing any clause, and `noCrossingIntervals` then fails. The word is also arbitrary. This is an argument on paper by group L, who proposed a corrected text.

Resting on it: 71.1, 71.2, 71.3, 71.5, 72.1, 72.9.

### 71.1 Proper and plane duality, filling and reversal

`IGBlueprint.n71_1` in `IGBlueprint/S71Summary.lean`

The two faults named here earlier (`lowerProper`, the stopped order) were repaired on 22 December. The statement has not been read again since, and it uses 68.4, whose text is being corrected.

Resting on it: 71.2, 71.3, 71.5, 72.1, 72.9.

### 71.2 Singularity of the projection clock

`IGBlueprint.n71_2` in `IGBlueprint/S71Summary.lean`

`projectionValue` moves a real target `e` with `targetMap e`, which sends `-e` to infinity and not `e`; 33.1 and 35.3 use `targetMap (-e)`. With positive probability the filling visits `-e` before `e`, and then the capacity is infinite too early and the first clause fails. This is an argument on paper. Both groups agreed on the corrected sign on 23 December; group L brings it with a proof.

Resting on it: none.

### 72.0 Conical bank germs without fusion

`IGBlueprint.n72_0` in `IGBlueprint/S72Cone.lean`

`sourceGerms` chooses the plane field after the sample and then takes `originRay` of it, which is an arbitrary value on a null set of fields, so the clause can be neither proved nor used; `lateComparisons` asks only for `B.valid`, without disks, graphs and the last entrance; the law should be `p.markedLaw`. The fault named here earlier (contacts at κ = 8) is not there: `occupied` asks for them only when κ < 8. Group L has a corrected text.

Resting on it: 72.1, 72.8, 72.9.

### 72.1 Proper conical duality

`IGBlueprint.n72_1` in `IGBlueprint/S72Cone.lean`

`anglePassage` runs a walk at a field whose law is singular to every law of the walk, so the clause can be neither proved nor used (an argument on paper); the argument of the chart is free up to 2πn, but the angles are meant on one sheet; `sourceGerms` and the law are as in 72.0. The fault named here earlier (contacts at κ = 8) is not there. Group L has a corrected text.

Resting on it: 72.9.

### 72.2 Local comparison of the conical radial path

`IGBlueprint.n72_2` in `IGBlueprint/S72Cone.lean`

`before` reads the spans of `p.markedWord`, but the theorem is stated under `p.law` and not under `p.markedLaw`, so the clause fails (checked in Lean by group L); the premise that the radius is at least twice the critical height is missing, and so are two conclusions of 47.2. Group L has a corrected text.

Resting on it: 72.0, 72.1, 72.5, 72.6, 72.7, 72.8, 72.9, 72.11.

### 72.6 Conical gluing across the fresh interval

`IGBlueprint.n72_6` in `IGBlueprint/S72Collision.lean`

The first half uses `oldLap`, and with it the walk of `bankPassage`, which has the fault described in 72.1; and it does not say that `p.banks x` has the shape on which the later nodes rely. Both groups agreed on the corrected text on 23 December; group L brings it.

Resting on it: 72.1, 72.7, 72.8, 72.9.

### 77.1 Ordered classification for IV 5.1

`IGBlueprint.n77_1` in `IGBlueprint/S77Ordered.lean`

The fault was in `OrderedResampling`, which is now repaired. Group L has a Lean proof from 77.0 and 81.1 with the new definition.

Resting on it: 29.10, 74.0, 74.2, 74.3, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8.

### 77.4 Constancy with fixed stubs and sector

`IGBlueprint.n77_4` in `IGBlueprint/S77Support.lean`

The reference laws of both paths use the word `bare`, but one of them has the word `p.word`, the ends and flanks of the ribbons need not be full, the pockets of the second path inside the stubs are not controlled, and only one of the two situations of the lemma is stated.

Resting on it: 29.10, 74.0, 74.2, 74.3, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 77.5, 78.1, 78.2, 79.1, 80.1, 80.2, 80.3, 80.4, 80.5, 81.1, 81.2.

### 77.5 Two retained ends suffice for common functions

`IGBlueprint.n77_5` in `IGBlueprint/S77Ordered.lean`

`retainedPair` and `singleEnds` read the time of the outer tip at the place of another point; both groups agreed on the corrected text (`outerTime`), which comes with our next round.

Resting on it: 29.10, 74.0, 74.2, 74.3, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 78.1, 78.2, 79.1, 80.1, 80.2, 80.3, 80.4, 80.5, 81.1, 81.2.

### 78.1 Two observed outer continuations

`IGBlueprint.n78_1` in `IGBlueprint/S78Annulus.lean`

`gaussianAfter`, on which `observationKernel` rests, takes the derivative of the chart at a boundary point, where it need not exist, and the chosen version of the disintegration may depend on the very datum tested.

Resting on it: 29.10, 74.0, 74.2, 74.3, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 78.2, 79.1, 80.1, 80.2, 80.3, 80.4, 80.5, 81.1, 81.2.

### 78.2 Uniqueness of the annular crossing law

`IGBlueprint.n78_2` in `IGBlueprint/S78Annulus.lean`

The marked predicate omits compatibility of the two receivers, inherited heights and force access, uniqueness is asked for arbitrary supplied data, and the entrance order is not fixed when both ends of a chamber are common.

Resting on it: 29.10, 74.0, 74.2, 74.3, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 79.1, 80.1, 80.2, 80.3, 80.4, 80.5, 81.1, 81.2.

### 79.1 The Gaussian annulus experiment

`IGBlueprint.n79_1` in `IGBlueprint/S79Gaussian.lean`

`AnnularCut.physicalMean` in S79GaussianData has the term γ·(height modulo 2π) where the paper has γ·height without a jump, so `twoGraphs` and `grows` have no witness and `experiment`, `successProbability` and `growthLaw` are arbitrary. Also `Marked` permits receiver offsets that no ordered crossing meets. The main fault is in `graphAt`: its law clause cannot be met. It asks that the field of the strip, read in a small disc, has the law of the zero-boundary field of that disc plus a function, but the variances differ, so `twoGraphs` has no provable witness. `graphAt` also uses the seed with a cone at the starting point, where the field of the strip is regular, and it fixes the angle only modulo 2π (on paper, two readers; no Lean disproof).

Resting on it: 29.10, 74.0, 74.2, 74.3, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 80.1, 80.2, 80.3, 80.4, 80.5, 81.1, 81.2.

### 80.1 Annular clock and regular cuts

`IGBlueprint.n80_1` in `IGBlueprint/S80Clock.lean`

For a boundary value whose mean does not jump at the force mark (radius twice the critical height), `growthCut` and `grows` leave the place of the new force mark free, so the third clause, that the marks are separated, cannot be proved.

Resting on it: 29.10, 74.0, 74.2, 74.3, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 80.2, 80.3, 80.4, 80.5, 81.1, 81.2.

### 80.2 A Gaussian slope

`IGBlueprint.n80_2` in `IGBlueprint/S80Clock.lean`

It uses `experiment` and `growthLaw`, which are arbitrary because of the jump in `physicalMean` (see 79.1); `diskMean` in S80ClockData asks for a limit at `cis y` for all real y, which no function meets; the right bank is not tied to the outer boundary data.

Resting on it: 29.10, 74.0, 74.2, 74.3, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 80.3, 80.4, 80.5, 81.1, 81.2.

### 80.3 Uniform probability of matching

`IGBlueprint.n80_3` in `IGBlueprint/S80Clock.lean`

Incompatible receiver offsets can make the success probability exactly zero for arbitrarily large modulus.

Resting on it: 29.10, 74.0, 74.2, 74.3, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 80.4, 80.5, 81.1, 81.2.

### 80.4 Removing the matching condition

`IGBlueprint.n80_4` in `IGBlueprint/S80Entrance.lean`

`successProbability` and `growthLaw` are arbitrary because of the jump in `physicalMean` (see 79.1); `gaussianSteps` chooses its reference measure by a condition that no measure meets; the statement needs a large first modulus.

Resting on it: 29.10, 74.0, 74.2, 74.3, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 80.5, 81.1, 81.2.

### 80.5 Initial domination at a fixed outer observation

`IGBlueprint.n80_5` in `IGBlueprint/S80Entrance.lean`

It inherits the faults of 80.4, `diskMean` has no witness, `diskFieldAtZero` has a term χ·arg z too much, and the hypotheses do not say that the steps come from `selectedTransitions`.

Resting on it: 29.10, 74.0, 74.2, 74.3, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 81.1, 81.2.

### 81.1 Two common winding statistics

`IGBlueprint.n81_1` in `IGBlueprint/S81Ends.lean`

The fault was in `OrderedResampling`, which is now repaired. The statement has not been read again since.

Resting on it: 29.10, 74.0, 74.2, 74.3, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 81.2.

### 81.2 Domination on two ends

`IGBlueprint.n81_2` in `IGBlueprint/S81Ends.lean`

The fault was in `OrderedResampling`, on which `fixedEnds` rests; it is now repaired. The statement has not been read again since.

Resting on it: 29.10, 74.0, 74.2, 74.3, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1.

## CHECK_SCOPE

### 72.8 Locality of the full proper conical banks

`IGBlueprint.n72_8` in `IGBlueprint/S72Collision.lean`

`bankGraph` uses the walk of `anglePassage`, which has the fault described in 72.1; nothing says that the walks start at the source with heights P/4 and 3P/4; the law should be `p.markedLaw`. The sign of `coneProjection`, named here earlier, is right. Group L has a corrected text.

Resting on it: 72.1, 72.9.

### 72.9 Proper-domain counterexamples at eight

`IGBlueprint.n72_9` in `IGBlueprint/S72Threshold.lean`

The field is pulled back along the covering map, which is not injective on the half-plane, so no such field exists; the endpoint case uses the same time for both banks, although the two parametrizations are independent; and the second half allows contacts before that time. Group L has a corrected text.

Resting on it: none.

### 72.11 Threshold on an old outer bank

`IGBlueprint.n72_11` in `IGBlueprint/S72Threshold.lean`

The chart of a valid comparison is free away from the path; and `bankPass` asks for the sum `c` only on the interval, so with another mark behind it the interval can be swallowed without being visited (an argument on paper). Group L has a corrected text.

Resting on it: none.

### 76.2 Equal lengths at repeated visits

`IGBlueprint.n76_2` in `IGBlueprint/S76Quantum.lean`

The first clause asserts strip readings with positive finite length for every pullback, which is a hypothesis in the paper and not a conclusion. Group L has a corrected text.

Resting on it: none.
