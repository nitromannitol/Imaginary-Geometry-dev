# Board-Only Root Patch for `IGBlueprint/S26Inverse.lean` (`IGBlueprint.n26_3`)

> Strictly board-only until live `neon4/lean/` is idle and Node 26.3 is verified.
> Preserves every frozen signature and docstring in `IGBlueprint/S26Inverse.lean` verbatim.

## Additive import (at top of `IGBlueprint/S26Inverse.lean`, alongside `N26_1Root`)
```lean
import IGBlueprint.Lib.N26_3Root
```

## Proof body of `theorem n26_3` (replacing only `sorry`)
```lean
  refine Lib.N26_3.n26_3_of_premises b k P z θ h γ hd hs ?_ ?_
  · intro hU i
    have hprop := Lib.N26_3.properData_around_local (θ * (Seed.flow k 0 0).σ)
      (by rcases hs.2.1.1 with ⟨hG, _⟩ | ⟨hT, _⟩; exacts [hG, absurd hT hU])
      hU hs.2.1.2.1
      (by rcases hs.2.1.1 with ⟨_, _, hm, _⟩ | ⟨hT, _⟩; exacts [hm, absurd hT hU])
      (hs.2.2.2.2 i).1
    have h22 := n22_1 (Seed.flow k 0 0) (around b.U (z i))
      (fun w => b.m (w + z i) + θ * (Seed.flow k 0 0).σ)
      (Lib.N26_1.flow_seed_good hs.1) hprop
    exact ⟨h22.2.1, h22.2.2.1, fun V hV => (h22.1 V hV).1⟩
  · intro hU i
    have hprop := Lib.N26_3.properData_around_local (θ * (Seed.flow k 0 0).σ)
      (by rcases hs.2.1.1 with ⟨hG, _⟩ | ⟨hT, _⟩; exacts [hG, absurd hT hU])
      hU hs.2.1.2.1
      (by rcases hs.2.1.1 with ⟨_, _, hm, _⟩ | ⟨hT, _⟩; exacts [hm, absurd hT hU])
      (hs.2.2.2.2 i).1
    exact (n26_1 k hs.1 (around b.U (z i))
      (fun w => b.m (w + z i) + θ * (Seed.flow k 0 0).σ) hprop).2
```
