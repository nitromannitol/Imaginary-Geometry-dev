# Additive Root Patch for `IGBlueprint/S08.lean` (Node `n8_3` ONLY)

- **Exclusive scope**: ONLY the `n8_3` proof body and ONE additive leading `import IGBlueprint.Lib.N8_3` in `IGBlueprint/S08.lean`.
- **Frozen statement**: 100% untouched (`n8_1`, `n8_2`, `n8_4` untouched; all defs untouched).
- **Import acyclicity**: `IGBlueprint.Lib.N8_3` -> `N8_3Remote` -> `N8_3Moving` -> `N8_1StageAlign`, `N6_1Setup`, `N2_3Stage`, `N2_4Swallow` — verified 100% `S07`-free and `S08`-free!
- **Current status**: Board-only draft (UNVERIFIED, pending `PID 3933257`). Currently reduces `IGBlueprint.n8_3` strictly to the single explicit named analytic premise `IGBlueprint.Lib.N8_3Remote.HasRemoteNonReturn k w v L`.

```lean
-- Additive leading import in IGBlueprint/S08.lean (once HasRemoteNonReturn is discharged):
import IGBlueprint.Lib.N8_3

-- Exact n8_3 proof body:
  exact Lib.N8_3.n8_3_of_nonreturn k hk w v L hw hd ht hL hb <nonreturn_proof>
```
