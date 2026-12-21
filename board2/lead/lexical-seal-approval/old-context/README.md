# Imaginary Geometry II–IV in Lean 4

Import `IGBlueprint` for all 367 statements. Names follow the frozen node IDs. For example, node 71.1 is `IGBlueprint.n71_1`. Each node has the proof body `by sorry`. The [statement index](../blueprint/lean-statements.tsv) gives the frozen source range and the Lean file and line for each declaration.

The package was built on work-comp with Lean 4.34.0-rc2 and the Mathlib revision recorded in `lake-manifest.json`. The relative `ig` link points to the `formalizations` directory at `leobon12/lean-research` main commit `0ffd58f86b0b856a455afb227d0d551721456bed`. Its 150 frozen dependency files match the supplied snapshot byte for byte. The Lake file imports those libraries directly by relative path.

From the `blueprint/` directory, run

```sh
source work/env.sh
(cd results/lean && lake build)
python3 results/tools/freeze.py
python3 results/tools/check-lean.py
```

The environment helper uses the binaries in `~/.elan/bin` and respects `MATHLIB_CACHE_DIR`, defaulting to `~/.cache/mathlib`. On another checkout, point `ig` at the matching upstream `formalizations` directory before building.

To regenerate the statement index and check that every name is exported by the aggregate module, run

```sh
python3 results/tools/check-lean.py --write-map --probe work/CheckExports.lean
(cd results/lean && lake env lean ../../work/CheckExports.lean)
```
