# Statements that need repair

These statements were found defective by a statement audit. They are not proved, and they
should not be read as theorems of the paper until they are repaired.

Eight statements are not proved, not needed for Imaginary Geometry II to IV: 69.2, 69.3, 69.4, 70.1,
76.2, 76.3, 76.4 and 76.5. No other statement needs them, and both groups took them out of the goals
on 23 December 2026.

- **REPAIR** (4): the statement as written has to be changed.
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

### 81.1 Two common winding statistics

`IGBlueprint.n81_1` in `IGBlueprint/S81Ends.lean`

The fault was in `OrderedResampling`, which is now repaired. The statement has not been read again since.

Resting on it: 74.0, 74.2, 74.3, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1, 81.2.

### 81.2 Domination on two ends

`IGBlueprint.n81_2` in `IGBlueprint/S81Ends.lean`

The fault was in `OrderedResampling`, on which `fixedEnds` rests; it is now repaired. The statement has not been read again since.

Resting on it: 74.0, 74.2, 74.3, 76.2, 76.3, 76.4, 76.5, 76.6, 76.7, 76.8, 77.0, 77.1.
