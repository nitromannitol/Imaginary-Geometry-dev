import IGBlueprint.Lib.N27_4_PlainWord
import IGBlueprint.Lib.N27_4_SlotDefs

/-! One graph for all plain words at a thin launch (Node 27.4, card 174). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem aux_agreement {k r : ℝ} (hk : 0 < k) (h41 : N4_6.Launch41 k)
    {M : Nest} (hM : M.valid) {Y : Launch} (hy : ThinLaunch M r Y) :
    ∃ J : Fld M.middle.inside → Curve, Measurable J ∧ Y.agreement M k J ∧
      ∀ w, PlainWord k r w →
        ∀ᵐ p ∂paired k w, J (Y.localField M k p.2) = Y.segment M p.1 := by
  have hin : points M.outer.inside ⊆ H := fun z hz => N37_3.inside_le_hWin hM.2.2.1 hz
  have hself : Y.matchesOn M k Y := fun x hx =>
    ⟨Iff.rfl, ⟨0, (hy.2.2.2 x hx).mono_left (nhdsWithin_mono _ hin),
      (hy.2.2.2 x hx).mono_left (nhdsWithin_mono _ hin)⟩, fun _ => rfl⟩
  obtain ⟨J, hJm, hJa, hJ⟩ := N5_2.fixed_launch_graph hk h41 hM hy.1 hself
  refine ⟨J, hJm, hJa, fun w hw => ?_⟩
  obtain ⟨b1, b2⟩ := thin_match hM hy hw
  exact (hJ _ b1 b2).1

end IGBlueprint.Lib.N27_4
