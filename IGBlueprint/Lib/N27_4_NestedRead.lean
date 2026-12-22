import IGBlueprint.Lib.N27_4_SlotDefs
import IGBlueprint.Lib.N27_4_WithinField
import IGBlueprint.Lib.N27_4_WithinSegment

/-! The opening graph is read through one auxiliary launch (Node 27.4, card 165). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem fixed_read {N M : Nest} (hN : N.valid) (hM : M.valid)
    {X Y : Launch} (hX : X.valid N) (hY : Y.valid M) (hw : Y.word = X.word)
    (hd : Disjoint (X.embed '' closure (onSphere N.inner.inside)) (Y.embed '' M.inner.edge.trace))
    (hsub : localCoord Y.embed '' points M.middle.inside ⊆ localCoord X.embed '' points N.middle.inside)
    {k : ℝ} (hk : 0 < k) {G : Fld N.middle.inside → Curve} {J : Fld M.middle.inside → Curve}
    (hg : X.agreement N k G) (hj : Y.agreement M k J) :
    ∀ᵐ w ∂openingLaw k N X, ∀ (h : HField) (c : Curve),
      c.start = pt 0 → c.trace ⊆ closure half → X.localField N k h = w →
      J (Y.localField M k h) = Y.segment M c → G w = X.segment N c := by
  haveI := N4_1.isProbabilityMeasure_paired hk hX.1.1
  have hj1 := hj.1
  rw [hw] at hj1
  have h1 : ∀ᵐ p ∂paired k X.word, ∀ (h : HField) (c : Curve),
      c.start = pt 0 → c.trace ⊆ closure half → X.localField N k h = X.localField N k p.2 →
        J (Y.localField M k h) = Y.segment M c → G (X.localField N k p.2) = X.segment N c := by
    filter_upwards [hg.1, hj1, N4_1.ae_paired_geom hk hX.1.1] with p h1 h2 h3 h c hc hc' he hJ
    rw [h1]
    rw [within_field hN hM hX hY hsub he, h2] at hJ
    exact within_segment hN hM hX hY hd h3.1 h3.2 hc hc' hJ
  exact AeFactor.ae_map_of_ae ((N4_1.measurable_localField hN hX k).comp measurable_snd)
    (p := fun w => ∀ (h : HField) (c : Curve), c.start = pt 0 → c.trace ⊆ closure half →
      X.localField N k h = w → J (Y.localField M k h) = Y.segment M c → G w = X.segment N c) h1

end IGBlueprint.Lib.N27_4
