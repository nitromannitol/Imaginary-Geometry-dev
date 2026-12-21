# Q009 · Section 22.1 declaration relocation · 2026-12-20

**APPROVED.** Under Ahmed’s 16:20 UTC rule I authorize a frozen baseline revision with sole parent `969e8c57734fd2c5c4564d5e2aed1ebe5e9dfcfa` (tree `c12bba94be527847ae2b3a25c87b03b5f444847b`) and exact tree `ddb9f79fd3d6dfaf36b7c7a08f3e6586c2b629ee`, subject to the independent review and verification below. **Zero audit record changes are authorized. Section 22.1 remains open.**

## Scope and evidence

I checked the old sources against the active seal, the lead’s files and the prior comparison revision `7a982497b2bef6c114dd5e821031a05ec51fbc07`. I independently reconstructed the prospective Git tree in memory from the parent and the proposed file bytes. The Git diff matches `board2/lead/q009-ray-relocation/proposal.patch` byte for byte and passes `diff --check`. Only the following three paths under `IGBlueprint/` change, all mode `100644`.

| Object | SHA-256 |
| --- | --- |
| `proposal.patch` | `8c84d43122ab93c3235b04b1ce3d9ad3294ff30598b0ff19ad4f4983f03b7bbf` |
| `S22.lean` before | `060d031f4123ee2fa4a6ee3f07baf7f0e3641b727306a36a8d2a0c2cd3c46521` |
| `S22.lean` after | `246d8557826ac922338dab70517ec2b0121ed561ce81277a7ae70500ecfd7a6d` |
| `S22Data.lean` added | `3ac0e0e316182200e9fe75beb7308ac4331c3ffeb20a70879d362bb54614bc17` |
| `Gauges.lean` before | `75463c724dc67ea008bdab389733c6ac3383dc50985167eb8a85c03da83b5761` |
| `Gauges.lean` after | `53b307f8da4aba1d11a51629e1dbced9fd321e0a5ba04c04fe60f474605c55b3` |
| Original 1,822-byte prefix through the blank line after `ProperGraph` | `aa3fa1b8232306b719dab3e07e2e9544d90f9c7cd4bd1ad92b48cb3e56bedeb2` |
| `theorem n22_1` through its conclusion, excluding ` := by` | `c4fcbae1b15490bdde1634a022b3e3b32fa7068f7814b2070ed479daa2711ec6` |

`S22Data` is the entire old prefix plus the namespace close. This retains `CompactExits`, options, opens, namespace, all three abbreviations and ten definitions in order. `S22` imports `S22Data` and keeps the complete suffix from the 22.1 docstring through the placeholder and namespace close byte-identical. Only the first import in `Gauges` changes.

This preserves P03 §22.1 and `IG.tex`, `prop:proper`, including the maximal preterminal path and local graphs. The exit prescription still uses the absolute field and the full open complement at stops. The posterior mixture, nesting with the same field, existence of an exhaustion and uniqueness of the maximal law for **every** exhaustion all remain. Both graph implications retain `PlaneGraph p` as premise. Recovery uses the local reduced restriction for the exit path and the reduced field for the countable geometric path code. Neither the bank integer nor a terminal landing is added to that code.

## Dependency check

The proposed frozen graph is acyclic. The unchanged `IGBlueprint.lean` directly imports `S22` and reaches all 281 modules under `IGBlueprint/` including `S22Data` and the same 367 distinct numbered theorems.

I also support the specified one-line `S22` to `S22Data` import redirects in the five **nonfrozen** `Lib/` helpers `N24_5H`, `N24_5Ray`, `N22_1AbsoluteGraph`, `N22_1LocalGraphUnique` and `N22_1RootAssembly`. These belong to the integration worktree only. With these and the `Gauges` redirect simulated in both lead and W1 sources, the six modules’ combined dependency closure no longer reaches `S22` and has no use of `n22_1`. The downstream users `N28_3Rank`, `N30_2Cpl` and `N30_2Meas` still reach `S22`. Keep the theorem available there. Check the final proof imports again when assembling the proof.

## Verification before adoption

I derived these expected `C` records from the active `verification-20261217/ig/audit-base.txt` and checked them against the existing lead audit. No affected name needs a defeq exception. Hash the bytewise sorted complete `C ` lines of each group, including the final LF.

| Group | Unique rows | SHA-256 |
| --- | ---: | --- |
| Old `S22` | 17 | `975a6d9030b63bf0cca796c18f3b0f320397048c41e4be64a28204b114d8685b` |
| New `S22Data` | 16 | `0dece45446c791055e7f88363e763d3266cea59c2947a186e9b8d175136ae2fe` |
| New `S22` | 1 | `d44382edbfad70cb41c27dac478c1e741b82bf3af7df65461cf7d94fecc3995d` |
| `Gauges` on either side | 65 | `d96e6971d252b7d3ddf270e7ce6c703fd948a8a13c9b1e28aaa5e739c390b222` |
| Combined on either side | 82 | `ead79a18cbb18d40ba2ec38a789ddad8906ec5ad9b554f81763f67f6520b7a7d` |

1. Check the actual LQ logs and compare old `S22` plus `Gauges` with new `S22Data` plus `S22` plus `Gauges` under identical dependencies. Compare names, kinds, full elaborated types and definition bodies. In addition to the proposed `verify.sh` membership check, verify the complete 82-row digest on **both** sides. Matching subsets could omit a declaration in both dumps. Use module ownership. For example, `Background.fits` belongs to `RayFamilies`. The transferred rows include `exhauster._proof_1`, `Maximal._proof_1` and `maximal._proof_1`. The retained row is exactly `C IGBlueprint.n22_1 thm 1316277306 -`.
2. Obtain the independent read-only review and run the unchanged frozen checker against the explicit prospective revision, leak and duplicate checks, full LQ build and 367-node audit on the integration. Check for stale imports and any new axiom or placeholder dependency. Keep `lake-base`, both audit registries, external approvals and checkers unchanged. Any unexplained mismatch requires resolution before adoption.
3. Record Q009, the exact parent, new revision and tree, source hashes, review and gate evidence in the decision register. Preserve the Q006 archive and tag the verified new baseline before advancing `frozen-base`.

My checks were read-only source, Git tree, import and existing audit comparisons. The lead retains elaboration and integration verification. This authorization grants no proof credit, new external dependency or mathematical change.
