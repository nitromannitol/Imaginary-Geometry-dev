import IGBlueprint.Lib.N27_4_ChartPrefix
import IGBlueprint.Lib.N27_4_PrefixUnique
import InteractingSLE.Spec.Sec7.ContinuityProb2Join

/-!
# Node 27.4: comparison of two branches with the same stopped segment (card 80)
-/

set_option autoImplicit false
noncomputable section

open Set IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_4

theorem fills_of_generated {a : Stage} (ha : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    (hl : a.life = ⊤) (s : ℝ≥0) : N37_3Ed.Fills a s := fun t _ =>
  (InteractingSLE.Sec7.IsGeneratingTrace.isGeneratingTraceIcc ha.1 hW.continuousOn h0
    (hl ▸ ENNReal.coe_lt_top)).2.1

/-- Card 80: two branches read through one chart from stages with the same segment up to `sq`
have the same cut at `s`, as soon as both cuts end before `sq`. -/
theorem cut_eq_of_segment_eq {g : SphereMap} (hg : IsReadChart g) {B B' Q Q' : Stage}
    (hB : B.generated) (hWB : Continuous B.W) (hB0 : B.W 0 = 0) (hlB : B.life = ⊤)
    (hsB : B.path.Simple) (hhB : halfChord B.path) (hiB : MapsTo B.path.run (Ioo 0 1) half)
    (hB' : B'.generated) (hWB' : Continuous B'.W) (hB0' : B'.W 0 = 0) (hlB' : B'.life = ⊤)
    (hsB' : B'.path.Simple) (hhB' : halfChord B'.path) (hiB' : MapsTo B'.path.run (Ioo 0 1) half)
    (hQ : Q.generated) (hWQ : Continuous Q.W) (hQ0 : Q.W 0 = 0) (hlQ : Q.life = ⊤)
    (hQ' : Q'.generated) (hWQ' : Continuous Q'.W) (hQ0' : Q'.W 0 = 0) (hlQ' : Q'.life = ⊤)
    (hinj : Function.Injective Q.η) (hinj' : Function.Injective Q'.η)
    (hfol : B.path.trace ⊆ g '' closure half) (hfol' : B'.path.trace ⊆ g '' closure half)
    (hpath : B.path.map (InverseOn g (closure half)) = Q.path)
    (hpath' : B'.path.map (InverseOn g (closure half)) = Q'.path)
    {sq s t t' : ℝ≥0} (hD : Q.segment sq = Q'.segment sq) (ht : t ≤ sq) (ht' : t' ≤ sq)
    (hs : B.η s = chartRead g Q t) (hs' : B'.η s = chartRead g Q' t') :
    (∀ r ≤ sq, Q.η r = Q'.η r ∧ Q.W r = Q'.W r) ∧
      t = t' ∧ B.track s = B'.track s ∧ B.η s = B'.η s := by
  have hagree := (N37_3Ed.agree_of_segment (N2_5.continuous_eta_of_generated hQ)
    (N2_5.continuous_eta_of_generated hQ') hWQ hWQ' hQ0 hQ0'
    (fills_of_generated hQ hWQ hQ0 hlQ sq) (fills_of_generated hQ' hWQ' hQ0' hlQ' sq) hD).2
  have hread : ∀ r ≤ sq, chartRead g Q' r = chartRead g Q r := fun r hr => by
    unfold chartRead
    rw [(hagree r hr).1]
  have hT : B.track s = chartRead g Q '' Icc 0 t :=
    track_eq_chart_image hg hB hQ hlQ hinj hfol hpath hs
  have hT' : B'.track s = chartRead g Q '' Icc 0 t' := by
    rw [track_eq_chart_image hg hB' hQ' hlQ' hinj' hfol' hpath' hs']
    exact image_congr fun r hr => hread r (hr.2.trans ht')
  have h := track_eq_of_chart_endpoint (sq := sq) hB hWB hB0 hlB hsB hhB hiB hB' hWB' hB0' hlB'
    hsB' hhB' hiB' (injective_chartRead hg hQ hlQ hinj).injOn ht ht' hT hT' hs
    (hs'.trans (hread t' ht'))
  exact ⟨hagree, h⟩

end IGBlueprint.Lib.N27_4
