# Merge set of node 79.1 over main c6bed2aa (igx-s4)

`Lib/X.lean` is module `IGBlueprint.Lib.X`; copy the files into `IGBlueprint/Lib/`. `LIST.tsv`: all 172 modules missing on main,
with source branch, path and blob. Taken from: c1 912a16550, group L 208aa6c9e, c5, s3 5642c9dc, s4, s1, c3.

## Names declared twice (read from the compiled files, over the whole import closure, 17443 modules)
- One clash: `N79_1EdgeReflect.differentiableOn_of_comp` and `.edge_reflect`, in main's `N79_1EdgeReflect` and c1's
  `N79_1ConReflect` (same text). Main's module is taken; `ConReflect` is dropped; `ConChart`, `ConChartTurn`, `ConStart` import main's.
- None between our `N79_1` files and the `N79_1Dkf` copies. There is no module `Lines79` on main or in the set, only `GaLines79`.
- Other repeats are generated names (equation lemmas, instances), all between modules already on main.
- 17 modules `N80_1Z*` on main had no compiled file here; their namespaces and declaration names were compared by text: no clash.

## Left out
- `N79_1DluEnd`, `N79_1DluRoot`, `N79_1DlsRoot`: they import c1's root (cycle); c1 imports the modules below them.
- `N79_1ConReflect` (above); `N79_1DmMkv` (nothing imports it).
- `HitFirstTransferStart`, `Covers`, `Unique`: statements with `sorry`, Penn P122-P124.

## Imports changed
The three above; in `HitFirstTransferBad` and `Join` the task names (`FirstTransferRoot`, `LandsNull`) became module names.

## Checked
The five changed files and `N79_1LandsNull` compile (c1's farm with main's `N79_1EdgeReflect`); 3 standard axioms where printed.
The whole set over main is NOT compiled by me: c5 is building c1's root closure over c6bed2aa (board2/c5/main80).
