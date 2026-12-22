import IGBlueprint.Lib.N27_4_ChartCompare

/-!
# Node 27.4: comparing two cuts when only one of them is known to end in time

Two branches are read through one chart from stages with the same segment up to `sq`. If the tip of
the first branch at time `s` is read before `sq`, then the tip of the second branch at the same
time `s` is read at the same time, and the two branches agree up to `s`.
-/

open Set IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_4

theorem cut_eq_of_first_read {g : SphereMap} (hg : IsReadChart g) {B B' Q Q' : Stage}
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
    {sq s t t' : ℝ≥0} (hD : Q.segment sq = Q'.segment sq) (ht : t ≤ sq)
    (hs : B.η s = chartRead g Q t) (hs' : B'.η s = chartRead g Q' t') :
    (∀ r ≤ sq, Q.η r = Q'.η r ∧ Q.W r = Q'.W r) ∧
      t = t' ∧ B.track s = B'.track s ∧ B.η s = B'.η s := by
  have hagree := (N37_3Ed.agree_of_segment (N2_5.continuous_eta_of_generated hQ)
    (N2_5.continuous_eta_of_generated hQ') hWQ hWQ' hQ0 hQ0'
    (fills_of_generated hQ hWQ hQ0 hlQ sq) (fills_of_generated hQ' hWQ' hQ0' hlQ' sq) hD).2
  have hread : ∀ r ≤ t, chartRead g Q r = chartRead g Q' r := fun r hr => by
    unfold chartRead
    rw [(hagree r (hr.trans ht)).1]
  have hT : B.track s = chartRead g Q' '' Icc 0 t := by
    rw [track_eq_chart_image hg hB hQ hlQ hinj hfol hpath hs]
    exact image_congr fun r hr => hread r hr.2
  have hT' : B'.track s = chartRead g Q' '' Icc 0 t' :=
    track_eq_chart_image hg hB' hQ' hlQ' hinj' hfol' hpath' hs'
  have h := track_eq_of_chart_endpoint (sq := max t t') hB hWB hB0 hlB hsB hhB hiB hB' hWB' hB0'
    hlB' hsB' hhB' hiB' (injective_chartRead hg hQ' hlQ' hinj').injOn (le_max_left t t')
    (le_max_right t t') hT hT' (hs.trans (hread t le_rfl)) hs'
  exact ⟨hagree, h⟩

end IGBlueprint.Lib.N27_4
