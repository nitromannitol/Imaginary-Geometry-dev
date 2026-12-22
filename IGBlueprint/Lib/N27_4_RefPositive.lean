import IGBlueprint.Lib.N27_4_RefCutData
import IGBlueprint.Lib.N27_4FiberBridge

/-! Two rational times separate the reference pair with positive probability (Node 27.4, card 211). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

namespace RefCut
variable {k : ℝ} {e : Side} {g : GatePair}
def positive (z : RefCut k e g) : Set HField :=
  {h | ActiveCapSep (z.A h) (z.B h) z.u z.v ∧ pt ((z.B h).η z.t) ∉ (z.A h).path.trace}

theorem choose_positive (hk : flowing k) (hg : g.ordered k e) :
    ∃ z : RefCut k e g, 0 < (refWordL k (e.sign * g.height k)).field k z.positive := by
  have h0 := exists_pos_prob_refPair_activeCapSep hk hg.2.2 .left
  simp only [Side.select, ↓reduceIte] at h0
  obtain ⟨⟨u, v⟩, hp⟩ := h0
  obtain ⟨h, ⟨hu, hv, -⟩, -⟩ := nonempty_of_measure_ne_zero hp.ne'
  exact ⟨⟨u, v, hu, hv⟩, hp⟩
end RefCut

end IGBlueprint.Lib.N27_4
