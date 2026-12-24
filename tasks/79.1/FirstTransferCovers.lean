import FirstTransferRoot

/-! # Node 79.1, `FirstTransfer`: the bad tails are cut out of the level lines

One field `h`, no probability. Given: any two lines `I.lineBefore p h true` are comparable for `Curve.Prefix`, and for each
level `n` with `1/(n+1) < I.modulus` the curve `G n h` is such a line and ends at a point with real part `I.modulus - 1/(n+1)`.
If `C` is a stopped tail in `J` of a line `B` (`B.part T₀ 1 = C.map (pt ∘ Ψ ∘ value)`) and `C` does not start along the edge line,
then `BadTail p I Rd G J h`: the same `C` is `(G n h).part a b` read through `Ψ`, for some `n` and `0 ≤ a < b ≤ 1`.

Route: `lineBefore` gives `B.trace ⊆ I.strip ∪ I.base`, so the real parts on `B` have a maximum below `I.modulus`. Take a level
`n` beyond that maximum. Then `G n h` is not a prefix of `B`, so `B` is a prefix of `G n h`: `B = (G n h).part 0 t`. `t > 0`
since `B` is simple. Hence `B.part T₀ 1 = (G n h).part (T₀*t) t`. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

theorem tailCovers (p : IGBlueprint.PairParameters) (hp : p.good) : TailCovers p := by
  sorry

end IGBlueprint.Root79Line2
