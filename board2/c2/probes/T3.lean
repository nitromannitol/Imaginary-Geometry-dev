import IGBlueprint.Lib.N6_4Holder
import IGBlueprint.Lib.N6_4Retime

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical

namespace IGBlueprint.Lib.N6_4
open IGBlueprint IGBlueprint.Lib N3_2 N5_3

local notation "I" => unitInterval


theorem T3 {k b : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) (hb : -2 < b)
    {side : Side} {c : Curve} (hc : c.Simple ∧ halfChord c) (hn : noRealInterval c side)
    {M : Measure Curve} (hM : HolderLaw k w side b c M) :
    ∃ F : (SideDisks side c → Curve) → Curve, Measurable F ∧
      (∀ᵐ (Y : SideDisks side c → Curve) ∂(Measure.infinitePi (X := fun _ : SideDisks side c => Curve) (sideDiskLaw (side := side) (c := c) k w b)),
        ∃ h : ∀ i, SidePiece side c i (Y i), F Y = N5_3.pastedPath hc h) ∧
      M = (Measure.infinitePi (X := fun _ : SideDisks side c => Curve) (sideDiskLaw (side := side) (c := c) k w b)).map F := by
  sorry

theorem T4 {k b : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) (hb : -2 < b)
    {side : Side} {c : Curve} (hc : c.Simple ∧ halfChord c) (hn : noRealInterval c side)
    {M : Measure Curve} (hM : HolderLaw k w side b c M) :
    ∃ F : (SideDisks side c → Curve) → Curve, Measurable F ∧
      (∀ᵐ (Y : SideDisks side c → Curve) ∂(Measure.infinitePi (sideDiskLaw (side := side) (c := c) k w b)),
        ∃ h : ∀ i, SidePiece side c i (Y i), F Y = N5_3.pastedPath hc h) ∧
      M = (Measure.infinitePi (sideDiskLaw (side := side) (c := c) k w b)).map F := by
  sorry

theorem T5 {k b : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) (hb : -2 < b)
    {side : Side} {c : Curve} (hc : c.Simple ∧ halfChord c) (hn : noRealInterval c side)
    {M : Measure Curve} (hM : HolderLaw k w side b c M) :
    ∃ F : (SideDisks side c → Curve) → Curve, Measurable F ∧
      (∀ᵐ Y ∂(Measure.infinitePi (sideDiskLaw (side := side) (c := c) k w b)), F Y = F Y) ∧
      M = (Measure.infinitePi (sideDiskLaw (side := side) (c := c) k w b)).map F := by
  sorry

theorem T6 {k b : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) (hb : -2 < b)
    {side : Side} {c : Curve} (hc : c.Simple ∧ halfChord c) (hn : noRealInterval c side)
    {M : Measure Curve} (hM : HolderLaw k w side b c M) :
    ∃ F : (SideDisks side c → Curve) → Curve, Measurable F ∧
      M = (Measure.infinitePi (sideDiskLaw (side := side) (c := c) k w b)).map F := by
  sorry

theorem T7 {k b : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) (hb : -2 < b)
    {side : Side} {c : Curve} (hc : c.Simple ∧ halfChord c) (hn : noRealInterval c side)
    {M : Measure Curve} (hM : HolderLaw k w side b c M) :
    ∀ Y : SideDisks side c → Curve, ∀ h : ∀ i, SidePiece side c i (Y i), N5_3.pastedPath hc h = N5_3.pastedPath hc h := by
  sorry

end IGBlueprint.Lib.N6_4
