import IGBlueprint.Lib.N27_4_SlotDefs
import IGBlueprint.Lib.N27_4_WallSegment
import IGBlueprint.Lib.N27_4_WallTest

/-! Readings of two launches agree on the slot test (Node 27.4, card 196). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem slot_test {G : Set HField} (hG : MeasurableSet G) {N : Nest} (hN : N.valid)
    (δ : ℝ) {F : HField → ℂ → ℂ} (hf : ∀ z ∈ H, Measurable fun h : G => F h.val z)
    {V C : HField → Curve} (hv : Measurable fun h : G => V h.val) (hc : Measurable C) :
    ∃ E, SlotTest G E N δ F V C := by
  obtain ⟨S, hS, hS2⟩ := wall_segment (Ω := G) hN (F := fun h : G => F h.val) hf
  have hcG : Measurable fun h : G => C h.val := hc.comp measurable_subtype_coe
  have m1 : MeasurableSet {h : G | WallTest δ (F h.val)} := measurableSet_wallTest hf δ
  have m2 : MeasurableSet {h : G | (C h.val).start = pt 0} :=
    hcG (N4_3Start.measurableSet_start (pt 0))
  have m3 : MeasurableSet {h : G | (C h.val).trace ⊆ closure half} :=
    hcG (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet
  have m4 : MeasurableSet {h : G | V h.val = S (h, C h.val)} :=
    measurableSet_eq_fun hv (hS.comp (measurable_id.prodMk hcG))
  have hD := ((m1.inter m2).inter m3).inter m4
  refine ⟨_, (MeasurableEmbedding.subtype_coe hG).measurableSet_image.2 hD, ?_, ?_, ?_⟩
  · rintro _ ⟨h, -, rfl⟩
    exact h.2
  · rintro _ ⟨h, ⟨⟨⟨h1, h2⟩, h3⟩, -⟩, rfl⟩
    exact ⟨h1, h2, h3⟩
  · intro h hh hw hst htr L hL hlim
    have key := hS2 ⟨h, hh⟩ L hL hlim (C h) hst htr
    constructor
    · rintro ⟨h', ⟨-, h4⟩, rfl⟩
      exact Eq.trans h4 key
    · intro h4
      exact ⟨⟨h, hh⟩, ⟨⟨⟨hw, hst⟩, htr⟩, h4.trans key.symm⟩, rfl⟩

end IGBlueprint.Lib.N27_4
