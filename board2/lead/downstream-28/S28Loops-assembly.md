# Exact root assembly after local proof verification

The board-only complete N28_1Assembly.lean proves the entire expanded frozen n28_1 statement using the actual clean closure RecordStop, retained-bank interval rule, stationary early closures, finite-cap cover and known collision event. Its 61-helper closure is acyclic and excludes S28Loops and N30_1RayLoops, conditional on the paired exact nonfrozen import/proof relocations. Actual Lean verification of all remaining helper modules and the precise root is pending; no numbered credit.

After actual verification, the only changes to the frozen file IGBlueprint/S28Loops.lean are one additive import

```lean
import IGBlueprint.Lib.N28_1Assembly
```

and the original n28_1 proof body

```lean
  exact Lib.N28_1Assembly.n28_1_strict p hp hk hc
```

All original predicate/theorem headers stay byte-identical. No new assumptions or top-level frozen declarations.
