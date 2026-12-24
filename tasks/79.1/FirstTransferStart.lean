import FirstTransferRoot

/-! # Node 79.1, `FirstTransfer`: `FirstStart` for every `Closing` map

`FirstStartClosing p` is `ClosingUnique → FirstStart p → AtGrown p (fun I J h _ => J.outer = I.outer → ∀ Ψ, Closing I J Ψ →
Easy I J Ψ → ∀ B, I.lineBefore p h true B → ∀ C, IsStoppedTail I J Ψ B C → StartsOnEdge p J (h restricted to J) C)`.
`FirstStart p` is the same conclusion for every `Φc` with `Closes I J Φ Φc`.

Route: inside `AtGrown` one has the growth arc `A`, the time `T` and the reading map `Φ`. With `J.outer = I.outer` these give the
structure `IGBlueprint.Root79Tail.Grown I J A T Φ`, and `IGBlueprint.Root79Tail.phiBar` gives `Φc` with `Closes I J Φ Φc`.
`Φc` is `Closing I J Φc`, so by `ClosingUnique` it equals `Ψ` on the closed strip of `J`. `Easy` and `IsStoppedTail` only use
values of the map on that closed strip (the trace of `C` lies in `J.strip ∪ J.base`), so both pass from `Ψ` to `Φc`. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

theorem firstStartClosing (p : IGBlueprint.PairParameters) (hp : p.good) : FirstStartClosing p := by
  sorry

end IGBlueprint.Root79Line2
