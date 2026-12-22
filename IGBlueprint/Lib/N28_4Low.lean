import IGBlueprint.Lib.N28_4Classes
import IGBlueprint.Lib.N28_4Pair
import IGBlueprint.Lib.N28_4Polarity

/-! Node 28.4 for `k ≤ 8/3`, with no open hypothesis: the pair law and the Borel tail labels. -/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.N28_4

/-- The permanent-merging law of two plane seeds for `k ≤ 8/3`. -/
theorem permanent_low {k : ℝ} (hk : flowing k) (h83 : k ≤ 8/3) (θ : ℝ) : PairLaw k θ :=
  pairLaw_low k θ hk h83 fun _ hy => polarity _ (flow_good hk) hk.2 hy

/-- Borel tail labels for `k ≤ 8/3`. -/
theorem classes_low {k : ℝ} (hk : flowing k) (h83 : k ≤ 8/3) (θ : ℝ) {b : Background}
    (hb : b.fits (.flow k 0 0)) (hu : b.U = ⊤) : ∃ L, Classes k θ b L :=
  classes_of_pairLaw k θ hk hb hu (permanent_low hk h83 θ)

end IGBlueprint.Lib.N28_4
