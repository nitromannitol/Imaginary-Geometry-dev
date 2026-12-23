`Root80_5Stubs.lean` compiles without errors; what is proved in it has the three standard axioms.
Proved: measurable_prefixRel, trace_prefixTo, exists_ne_zero, prefix_ray (a marked stub which is an initial part of another lies on the same ray). Stated only: RestartsSome (79.1), GrowthNested, TailCoupled.
NOT proved: LevelStubs, LevelApproach. Meant: LevelStubs from GrowsSome, GrowthVersion, CutMeasurable, RestartsSome and GrowthNested: equal levels over cuts n and n+1 agree by TailCoupled and restart, then prefix_ray.
GrowthNested (new): for u < s, a.s. the stub grown to level s is an initial part of the stub grown to level u. I did not see how to get it from 79.1.

