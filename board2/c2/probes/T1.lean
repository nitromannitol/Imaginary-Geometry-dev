import IGBlueprint.Lib.N6_4Holder
import IGBlueprint.Lib.N6_4Retime

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical

namespace IGBlueprint.Lib.N6_4
open IGBlueprint IGBlueprint.Lib N3_2 N5_3

local notation "I" => unitInterval


/-- **A holder law is the image of the product law of its pieces** under one
measurable pasting map. -/
theorem T1 {k b : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) (hb : -2 < b)
    {side : Side} {c : Curve} (hc : c.Simple ∧ halfChord c) (hn : noRealInterval c side)
    {M : Measure Curve} (hM : HolderLaw k w side b c M) :
    ∃ F : (SideDisks side c → Curve) → Curve, Measurable F ∧
      (∀ᵐ Y ∂(Measure.infinitePi (sideDiskLaw (side := side) (c := c) k w b)),
        ∃ h : ∀ i, SidePiece side c i (Y i), F Y = N5_3.pastedPath hc h) ∧
      M = (Measure.infinitePi (sideDiskLaw (side := side) (c := c) k w b)).map F := by
  sorry

/-- **A holder law is the image of the product law of its pieces** under one
measurable pasting map. -/
theorem T2 {k b : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) (hb : -2 < b)
    {side : Side} {c : Curve} (hc : c.Simple ∧ halfChord c) (hn : noRealInterval c side)
    {M : Measure Curve} (hM : HolderLaw k w side b c M) :
    ∃ F : (SideDisks side c → Curve) → Curve, Measurable F ∧
      (∀ᵐ Y ∂(Measure.infinitePi (sideDiskLaw (side := side) (c := c) k w b)),
        ∃ h : ∀ i, SidePiece side c i (Y i), F Y = N5_3.pastedPath hc h) ∧
      M = (Measure.infinitePi (sideDiskLaw (side := side) (c := c) k w b)).map F := by
  refine ⟨fun _ => default, ?_, ?_, ?_⟩ <;> sorry

end IGBlueprint.Lib.N6_4
