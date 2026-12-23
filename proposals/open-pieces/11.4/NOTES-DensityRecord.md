# `density_record` of 11.4: proved

`DensityRecord-CompareRoot.lean` is our root of the comparison with `density_record` proved: `#print axioms IGBlueprint.Root11_4Compare.density_record` gives `propext`, `Classical.choice`, `Quot.sound`. The statement has the same words as in `Steps114.lean`. The file still contains two other theorems with `sorry` (`protected_longer` and `redraw_record`), so `compare_stmt` is not proved by it.

It was compiled on 23 December, 13:59 UTC, over the modules `N11_4{GateDefs,CupMap,Mod,CupPart,CupEx,CupShield,LabelBox,Models,CupDisc,CupMass,CardMCut,CardMRestore,CardMUsable,CardMVisit,CardM}` of `team/c6` at `2b8c2395` and the library of that time. It has not been compiled again over the present `main`.

Idea: the record misses only points of the completion below `e^(L-D)` or above `e^(D-L)`, so the distance from a mark to the record is at most twice the distance to the completion. Koebe in the slit domain of one side then compares `sideD` with the quotient of the mark and that distance. `g` is the product of these quotients with the exponents. The lemmas are in the namespace `IGBlueprint.Root11_4Dens`.
