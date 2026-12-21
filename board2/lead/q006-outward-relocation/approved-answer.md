# Question 006 · Section 42.1 frozen definition relocation · 2026-12-20

**APPROVED.** Under Ahmed’s 16:20 UTC rule I authorize exactly frozen tree `c12bba94be527847ae2b3a25c87b03b5f444847b` on parent `ce59572e7f5e022c44c1624c944c63099fca9bbe` (old tree `1ee4723097cb204711ba657cf273512534446d3b`). Adoption requires the independent review and verification below. **Zero audit record changes are authorized. Section 42.1 remains open.**

## Exact scope

I regenerated the patch from the three sources in `board2/lead/q006-outward-relocation` and independently reconstructed the proposed Git tree. Only these two paths under `IGBlueprint/` change, both mode `100644`.

| Object | SHA-256 |
| --- | --- |
| `proposal.patch` | `ade97161ccebeddbedb99764a879d2d557fd8ced9540736d871dae1b69ca8722` |
| `S42Continuation.lean` before | `189e1fa804300d9ec06d83529eb5db28b233fde80f0852e8ad53b919891b0f28` |
| `S42Continuation.lean` after | `c603ba82a5ebc277dc0775ee7fdd4d620b443f3b11c10df4850938b30a96cfb2` |
| `OutwardAssertions.lean` added | `5e34d078900810e438998374143a78e20fa25e9024231237a46de85247e2a127` |
| Moved namespace block before and after, including final LF | `8fcb5f12367d944cf1dedc8bc2184ee6aff0291e5c88bfd0c59bbb454d2daec9` |
| Old and new `theorem n42_1` through the conclusion, excluding ` := by` | `ccd0038c62a3c9823c45944cba85321e22cb21c5ecb13fe0cb4be7b8f4c01179` |

The five `IGBlueprint.Outward` definitions retain their exact source, order, namespace, options, opens and import of `IGBlueprint.Outward`. The new import in `S42Continuation` exposes those same names to existing clients. The entire suffix from the 42.1 docstring through the original proof placeholder and namespace close is byte-identical. The frozen graph is acyclic. The unchanged package entry point reaches all 280 modules and the same 367 numbered theorems.

This preserves the obligations of blueprint `parts/P05.md` §42.1 and the continuation argument in `IG.tex`, `lem:unzipword`. In particular, `works` retains every stage’s vertex and active height conditions. In `cutLaw`, only the active kernel uses the restricted law. Recovery, the Green law and the projection test including avoidance retain the full law. The conclusion requires `cutLaw` for the result and every stage. No bound on automatic advances has been added.

## Required verification before adoption

1. Independently review the exact diff and compare the old module with the union of the two new modules under the same dependencies. Check the LQ logs, full elaborated types and all five definition bodies. Require exactly the seven unique records below on both sides, including Lean’s generated theorem. The proposed script’s lower bound of six and membership test alone would miss an omission. I verified these rows against the sealed and pre-move audit data.

```text
C IGBlueprint.Outward.avoidsVertices def 2160426760 33377473
C IGBlueprint.Outward.cutLaw def 1150699433 1955318396
C IGBlueprint.Outward.cutLaw._proof_1 thm 1237143868 -
C IGBlueprint.Outward.heights def 1924213554 22518279
C IGBlueprint.Outward.recordsOnly def 487526410 355657558
C IGBlueprint.Outward.works def 648318256 1666152149
C IGBlueprint.n42_1 thm 1722951730 -
```

The seven lines including final LF have SHA-256 `068cb30c3949a4cfd109d84014656bd07d00d01e9332fee5aa9c2c0fe689e951`.

2. Remove the private `N42_1Spec` copies before integration. Support proofs must use the originals via `OutwardAssertions` without importing `S42Continuation` transitively. Check new strict helpers for standard axioms only. The relocation earns no proof credit.
3. Run the unchanged frozen checker against the explicit prospective revision, leak and duplicate checks, a full LQ build and the full 367-node audit. Keep `lake-base`, `audit-base.txt`, `audit-defeq.txt` and the checkers unchanged. Refer any mismatch outside existing approvals for separate review.
4. Record Q006, the exact hashes, independent review and gate evidence in the decision register. Preserve the Section 76 archival tag and archive the verified new revision before advancing `frozen-base`.

I reviewed the sources and seal read-only. The lead retains elaboration, integration and gate verification.
