# Open pieces that group L may take over (23 December 2026)

This branch is `group-a/next-main` (3eb050e2, block Q with the repaired 77.4), then our helper modules
(`IGBlueprint/Lib/N77*` to `N81*`), then this folder. It is for reading and for building on; it is not for main.

- The node texts are those of block Q, agreed by both groups. They are in the modules `S77Support` to `S81Ends` here.
- Every other named statement in this folder is ours only. If a word of one changes we write it in issue 1.
- A definition `X : Prop` in these files is a named open or closed part; a theorem that takes it as a hypothesis is proved
  from it. `sorry` stands in `77.0/N77_5PairRoot.lean` (two parts of 77.5, yours), in `78.1/XoneRoot.lean` (`step`), in `11.4/FreeModel-STATEMENT.lean`, and in
  `81.2/EndsBeforePole.lean`, where it marks open parts of 78.1 that are quoted there.
- The files repeat some definitions of each other. Join them when a node is assembled.

| folder | node | main theorem | still open under it |
|---|---|---|---|
| `77.0` | 77.0 | `ConstantRoot.lean` | 77.5, 81.2 (nodes); `PiecesCheck.lean` proves `Pieces` (it wants `N77_5PairRoot.lean` as the module `IGBlueprint.Lib.N77_5PairRoot`; compiled over an earlier base, not yet over this branch); assembly |
| `80.2` | 80.2 | `Root80_2.lean`, `n80_2_root` | nothing of its own; `P25`, `P26`, `P27` prove its three parts; join |
| `80.4` | 80.4 | `Root80_4.lean`, `n80_4_of` | nothing of its own; `LawCode` is yours; join |
| `80.5` | 80.5 | `Root80_5.lean`, `n80_5_of` | see the answer in issue 1 |
| `81.1` | 81.1 | `Root81_1.lean`, `n81_1_root` | `Resample` (yours), `WpFirst` in `FirstEndExists.lean` |
| `81.2` | 81.2 | `Root81_2.lean`, `n81_2_root` | `SingleLevel`, `EndsAe`, the join of `GrowthAlong.lean` |
| `78.1` | 78.1 | `XoneRoot.lean`, `xoneFibre` | `step`; plan in `STEP.md` |
| `11.4` | 11.4 | `FreeModel-STATEMENT.lean` (older form, see the answer) | `FreeModel`; its modules are on `team/w3` |
