# Planned Exact Root Wiring for Node 9.1 (`IGBlueprint/S09.lean`)

**Status**: Board-only draft (`board2/n1/n9_1_drafts/N9_1.lean`), UNVERIFIED (pending `PID 3933257` safe-idle boundary and verification of higher-priority `76.1` Checkpoint 1 -> `7.2` -> `7.3` -> `8.1`).

## Import Acyclicity Verified
- `IGBlueprint.S06` closure excludes `IGBlueprint.S09` (`S09=False`).
- `IGBlueprint.Lib.N6_3Field`, `IGBlueprint.Lib.N6_3Init`, `IGBlueprint.Lib.N6_3Match`, `IGBlueprint.Lib.N7_1All`, `IGBlueprint.Lib.N7_1` all exclude `IGBlueprint.S09` (`S09=False`).

## Exact Additive Leading Imports in `IGBlueprint/S09.lean`
```lean
import IGBlueprint.S06
import IGBlueprint.Lib.N9_1
```

## Exact `n9_1` Proof Body in `IGBlueprint/S09.lean`
```lean
theorem n9_1 (k : ℝ) (p : Profile) (hk : ordinary k) (hp : p.valid) :
    EndTrivial (p.reference k) := by
  exact Lib.N9_1.n9_1_of_n6_3 (fun k w hk hw => n6_3 k w hk hw) k p hk hp
```

## Expected Axiom Audit
- `IGBlueprint.Lib.N9_1.protectedWord_legal`, `init_germ_of_pos`, `init_germ_pos`, `hterm_run_pos`, `chart_ident0_pos`, `endTrivial_of_hid_pos`: standard three axioms `[propext, Classical.choice, Quot.sound]` only.
- `IGBlueprint.Lib.N9_1.termIdent_four`, `endTrivial_four`, `n9_1_of_n6_3`: standard three + sole reviewed carrier `IGBlueprint.External.WangWuLevel.level_line_reversal` (via `N7_1All.reversal_four`).
- `IGBlueprint.n9_1`: inherits `IGBlueprint.n6_3` (open, C1's lane) + `IGBlueprint.External.WangWuLevel.level_line_reversal`.
