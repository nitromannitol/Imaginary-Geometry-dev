# Staged Board-Only Patch for `IGBlueprint/S29Cones.lean` (`n29_7`)

Do NOT apply to live `neon4/lean/` while any LQ build is running.
Apply ONLY after `n29_5` and `n29_6` are built/integrated in our tree.

## Patch to `IGBlueprint/S29Cones.lean`

1. Add import at top of `IGBlueprint/S29Cones.lean`:
```lean
import IGBlueprint.Lib.N29_7Root
```

2. Replace `sorry` in `theorem n29_7` (preserving the exact frozen statement verbatim):
```lean
theorem n29_7 {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ)) :
    let X := fun x => γ x 0
    let A := fun x => (X x).ground
    Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
    (∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (A x) ((X x).companion (γ x 1))) ∧
    Conditional P A (fun x => (X x).groundField p (h x)) (LensFields p (θ 0) (θ 1)) := by
  exact IGBlueprint.Lib.N29_7.n29_7_main p P θ h γ hp hk hg hd
```
