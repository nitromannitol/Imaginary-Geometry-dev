# Exact Wiring Patch for `IGBlueprint/S29Banks.lean` (Node 29.6)

Note: `IGBlueprint/S29Banks.lean` is a frozen statement file. Its theorem statement `n29_6` and
definitions `PlaneRay.freshTip`, `PlaneRay.outerArc`, `PlaneRay.banksAt` are NOT modified.
Only the `import` header and `sorry` body of `n29_6` are replaced when `n22_1` is published
(or Clause 1 alone can be wired unconditionally immediately).

```lean
import IGBlueprint.Lenses
import IGBlueprint.S22
import IGBlueprint.Lib.N29_6Root
```

Body of `IGBlueprint.n29_6`:
```lean
theorem n29_6 (p : Seed) (hp : p.good) (hk : p.q < 4) :
    (∀ᵐ e ∂p.rayLaw, ∀ t, e.freshTip t → e.banksAt t) ∧
    ∀ U m, properData U m → ∀ V, exitWindow V U →
    ∀ᵐ x ∂exitJoint p m V U, ∀ t ≤ x.1.exitTime V, x.1.freshTip t → x.1.banksAt t := by
  exact Lib.N29_6.n29_6_of_exitUnique p hp hk
    (fun U m hU V hV => ((n22_1 p U m hp hU).1 V hV).1)
```

Note: `Lib.N29_6.FreshTip`, `Lib.N29_6.OuterArc`, and `Lib.N29_6.BanksAt` are definitionally
equal (`rfl`) to `PlaneRay.freshTip`, `PlaneRay.outerArc`, and `PlaneRay.banksAt` respectively!
