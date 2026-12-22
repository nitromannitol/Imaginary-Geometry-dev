import IGBlueprint.Lib.N62_4SharedSector
import IGBlueprint.Lib.N62_4HeldChartEvent
import IGBlueprint.S04Local

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4

/-- Exact 62.4, proved on the simultaneous held chart carrier. -/
theorem terminal_comparison {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (k : ℝ) (A B : Ω → HeldStage)
    (hk : flowing k) (hP : IsProbabilityMeasure P) (ha : heldLaw k P A) (hb : heldLaw k P B) :
    ∀ᵐ x ∂P, ∀ s g m, g ∈ Ioo (-2) (avoid k) → -2 < m →
      terminalWeights (A x) s g m → terminalWeights (B x) s g m →
      (A x).X.life = ⊤ → (B x).X.life = ⊤ →
      ∀ r F G, sharedSector k r s (A x) (B x) F G →
        commonTerminal r (A x) (B x) F G := by
  letI : IsProbabilityMeasure P := hP
  obtain ⟨G,S,E,U,hU,hReady,hFull,hTest,hCode,hBoth⟩ :=
    exists_held_chart_event hk (n4_1 k hk.1).1 ha hb
  filter_upwards [hBoth] with x hx
  obtain ⟨⟨haR,haG,haS,haF⟩,⟨hbR,hbG,hbS,hbF⟩⟩ := hx
  intro s g m hg hm hwa hwb haTop hbTop r F F' hShared
  exact shared_sector_of_held_samples hk haR hbR haG hbG (haS haTop).1 (hbS hbTop).1
    haF hbF haTop hbTop hReady hTest hCode hg hm hwa hwb hShared

end IGBlueprint.Lib.N62_4
