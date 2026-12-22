import IGBlueprint.Lib.N25_6GroundedRepresentative
import IGBlueprint.Lib.N25_6TerminalMatchBanks
import IGBlueprint.Lib.N22_1SeamPlateau
import IGBlueprint.Lib.N27_1_BaseEscape
import IGBlueprint.Lib.N27_1_HalfTranslate

/-! 27.1: a local bank chart around a real point. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6
open scoped N25Bank

theorem LocalBank {f : ℂ → ℂ} {c : ℝ} {A : Window} (hd : DifferentiableOn ℂ f IGBlueprint.H)
    (hi : InjOn f IGBlueprint.H) (hm : MapsTo f IGBlueprint.H (points A))
    (he : realEscape A f c) {ψ : ℂ → ℝ} {v : ℝ}
    (h : ∀ᶠ w in 𝓝[IGBlueprint.H] (c : ℂ), ψ (f w) = v) :
    ∃ r > 0, BankChartHyp[points A,r,(fun w : ℂ => f (w+c))] ∧
      ∀ z ∈ (fun w : ℂ => f (w+c)) '' halfDisk r, ψ z = v := by

  obtain ⟨d, hd0, hd'⟩ := HalfTranslate h
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 (BaseEscape he)
  refine ⟨min d ε, lt_min hd0 hε, ?_, hd' _ (min_le_left _ _)⟩
  have hsub : halfDisk (min d ε) ⊆ IGBlueprint.H := inter_subset_left
  have htr : MapsTo (fun w : ℂ => w + c) (halfDisk (min d ε)) IGBlueprint.H := by
    intro w hw
    show 0 < (w + (c : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]
    exact hw.1
  refine ⟨lt_min hd0 hε, hd.comp (differentiableOn_id.add_const _) htr,
    hi.comp (fun a _ b _ h => add_right_cancel h) htr, hm.comp htr, ?_⟩
  intro x hx L hL hLc
  have hx0 : dist x 0 < ε := by
    rw [Real.dist_eq, sub_zero]
    exact lt_of_lt_of_le (abs_lt.2 hx) (min_le_right _ _)
  exact Filter.Eventually.filter_mono (nhdsWithin_mono _ hsub) (hε' hx0 L hL hLc)

end IGBlueprint.Lib.N27_1
