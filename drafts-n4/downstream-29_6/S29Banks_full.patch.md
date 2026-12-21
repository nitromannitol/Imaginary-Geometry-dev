# Combined Full Wiring Patch for `IGBlueprint/S29Banks.lean` (Nodes 29.5 + 29.6)

Together, `board2/n4/downstream-29_5/` (100% unconditional) and `board2/n4/downstream-29_6/`
(Clause 1 unconditional, Clause 2 conditional only on `n22_1` exit-law uniqueness) close the
ENTIRE `IGBlueprint/S29Banks.lean` file with ZERO modifications to any frozen statement or
definition:

```lean
import IGBlueprint.Lenses
import IGBlueprint.S22
import IGBlueprint.Lib.N29_5Root
import IGBlueprint.Lib.N29_6Root
```

- `n29_5` body:
```lean
  exact Lib.N29_5.n29_5_root p P θ h γ hp hk hg hd
```

- `n29_6` body:
```lean
  exact Lib.N29_6.n29_6_of_exitUnique p hp hk
    (fun U m hU V hV => ((n22_1 p U m hp hU).1 V hV).1)
```
