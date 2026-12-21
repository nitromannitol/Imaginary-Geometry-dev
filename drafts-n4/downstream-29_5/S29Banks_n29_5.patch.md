# Board-Only Patch for `IGBlueprint/S29Banks.lean` (`n29_5`)

Target file (when live tree is at safe idle after primary `24.1`, `24.2`, `26.1`, `26.3`):
`IGBlueprint/S29Banks.lean`

## Frozen Statement Preservation
- Exact frozen signature of `IGBlueprint.n29_5` is **100% preserved** (zero signature changes, zero extra premises, zero edits to `n29_6` or `PlaneRay`).
- Only changes:
  1. Add `import IGBlueprint.Lib.N29_5Root` right after `import IGBlueprint.Lenses`.
  2. Replace `sorry` in `theorem n29_5` with `exact Lib.N29_5.n29_5_main p P θ h γ hp hk hg hd`.

## Exact Diff
```diff
 import IGBlueprint.Lenses
+import IGBlueprint.Lib.N29_5Root
 
 set_option autoImplicit false
@@ -16,7 +17,7 @@ theorem n29_5 {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
       let a := sheets p (θ 0) (γ x 0)
       let b := sheets p (θ 1) (γ x 1)
       logPartition (a 0) (b 0) (a 1) := by
-  sorry
+  exact Lib.N29_5.n29_5_main p P θ h γ hp hk hg hd
```
