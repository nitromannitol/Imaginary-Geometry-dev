# Board-Only Root Patch for Node 24.2 (`IGBlueprint.n24_2`)

This patch is strictly board-only and NOT applied to `neon4/lean/` while Node 24.1 verification is active.

## Exact Additive Import in `IGBlueprint/S24Window.lean`

Add after `import IGBlueprint.Lib.N24_1Assembly`:

```lean
import IGBlueprint.Lib.N24_2Root
```

## Exact Proof Body Replacement for `IGBlueprint.n24_2`

Preserve the frozen statement of `IGBlueprint.n24_2` byte-for-byte; replace only `sorry` with:

```lean
/-- 24.2. Both the driven trace and the full coupled law are identified. -/
theorem n24_2 (q b C : ℝ) (a : CircleWord) (hq : 0 < q) (ha : a.legal)
    (J : Measure DiskPair) (hJ : DiskSurvival q b C a J) :
    Recovers J Prod.snd Prod.fst ∧ J = diskK q b C a :=
  Lib.N24_2.n24_2_of_diskGraph hq (fun o hv J' hDS' => (n24_1.2 q b C o hq hv).2 J' hDS') ha J hJ
```

## Closure & Static Properties Verified
- `N24_2*` (7 modules: `N24_2CanonOpening`, `N24_2StepDecode`, `N24_2ProjTest`, `N24_2RestartInvariance`, `N24_2Assembly`, `N24_2RechartAndIter`, `N24_2Root`):
  - `0` `sorry`, `0` `admit`, `0` new `axiom`s
  - Acyclic `IGBlueprint` closure strictly excluding `S24Window`
  - Depends on `n24_1` ONLY through explicit premise `DiskGraphPremise q b C` (`n24_1.2`)
  - Discharges `RestartInvarianceAll q b C` internally via `N24_2RestartInvariance.exists_restartInvariance` (both `ProjectionTest` and conditional characteristic functions via `N24_2ProjTest`)
