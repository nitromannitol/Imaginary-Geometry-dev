# Proposed `IGBlueprint/S26Inverse.lean` Patch for Node 26.1 (`IGBlueprint.n26_1`)

Apply ONLY once `IGBlueprint.n22_1` is published (or in a joint verification branch carrying `n22_1`)
and after `IGBlueprint/Lib/N26_1*.lean` are verified. Frozen statement of `n26_1` is UNCHANGED;
`n26_3` is UNTOUCHED.

## Additive Imports in `IGBlueprint/S26Inverse.lean`

```lean
import IGBlueprint.Capacity
import IGBlueprint.S24Coordinate
import IGBlueprint.S22
import IGBlueprint.Lib.N26_1Root
```

(Check import acyclicity at integration time: `S22` imports only `S22Data` → `CompactExits` → `S21Entrance` + `Windows`, while `S26Inverse` is a downstream leaf, so `import IGBlueprint.S22` is completely acyclic.)

## Exact `n26_1` Proof Body (replacing `sorry` at `IGBlueprint/S26Inverse.lean:25`)

```lean
theorem n26_1 (k : ℝ) (hk : flowing k) (U : Window) (m : ℂ → ℝ) (hu : properData U m) :
    let p := Seed.flow k 0 0
    (∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O →
      let J := exitJoint p m V U
      ∀ τ, GeometricExit V J τ → ∀ g, plateau (closure (points O)) U g 1 →
        BankPosterior J τ (period k) m g) ∧
    ∀ V, Exhausts U V → ∀ J, Maximal p U m V J →
      let Z := fun y : MaxPair U => fun i => (y.1 i).exitPath (V i)
      Recovers (J.restrict {y | divergent U (Z y)}) Z
        (fun y => fun i => (y.1 i).index ((y.1 i).exitTime (V i))) :=
  Lib.N26_1.n26_1_of_exitUnique k hk U m hu
    (fun V hV => ((n22_1 (Seed.flow k 0 0) U m (Lib.N26_1.flow_seed_good hk) hu).1 V hV).1)
```
