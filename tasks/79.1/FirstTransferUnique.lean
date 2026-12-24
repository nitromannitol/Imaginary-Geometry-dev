import FirstTransferRoot

/-! # Node 79.1, `FirstTransfer`: there is only one `Closing` map

No probability. `Closing I J Ψ` says: `Ψ` is continuous on the closed strip `{re ∈ [0, J.modulus]}`, on `J.openStrip` it maps into
`I.openStrip` with `I.logPoint (Ψ w) = J.logPoint w`, and it tends to `I.modulus` at `J.modulus` from inside `J.openStrip`.

Route: by `logPoint_fibre` (in `HitRoot`: two points of `I.openStrip` with the same `logPoint` differ by `k * (2πi)`), on
`J.openStrip` the difference `Ψ - Θ` takes values in `2πiℤ`. It is continuous and the open strip is connected, so it is constant;
the limit at `J.modulus` makes it `0`. Then pass to the closure of the open strip by continuity. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

theorem closingUnique : ClosingUnique := by
  sorry

end IGBlueprint.Root79Line2
