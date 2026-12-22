import IGBlueprint.Lib.N27_4Hull
import IGBlueprint.Lib.N27_4_CutData
import IGBlueprint.Lib.N27_4_NoReturnSide
import IGBlueprint.Lib.N27_4_RefSupply

/-! No return of the reference pair (Node 27.4, card 109). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem no_return_of_tracks {k : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e) {tL tR : ℚ}
    {E : Set HField} (hE : MeasurableSet E) {f : HField → ℂ → ℂ}
    {a : HField → ℂ → ℝ} {uL uR : HField → ℝ}
    (hr : RefGeom k e g tL tR E f a uL uR)
    (hm : ∀ z ∈ H, Measurable (E.indicator fun h => f h z))
    (hdeter : ∀ x ∈ E, ∀ y ∈ E,
      (N62_4.uniformStageGraph ((k, refWordL k (e.sign * g.height k)), x)).track (tL : ℝ).toNNReal =
      (N62_4.uniformStageGraph ((k, refWordL k (e.sign * g.height k)), y)).track (tL : ℝ).toNNReal →
      (N62_4.uniformStageGraph ((k, refWordR k (e.sign * g.height k)), shift x (-(e.sign * g.height k)))).track (tR : ℝ).toNNReal =
      (N62_4.uniformStageGraph ((k, refWordR k (e.sign * g.height k)), shift y (-(e.sign * g.height k)))).track (tR : ℝ).toNNReal →
      EqOn (f x) (f y) H)
    (K : ℕ → Set ℂ) (hK : ∀ n, IsClosed (K n)) :
    NoReturn k e g tL tR E f K := by
  have hd := hg.2.2
  have hcA : Measurable fun h : HField =>
      N62_4.uniformStageGraph ((k, refWordL k (e.sign * g.height k)), h) :=
    N62_4.measurable_uniformStageGraph.comp (measurable_const.prodMk measurable_id)
  have hcB : Measurable fun h : HField =>
      N62_4.uniformStageGraph ((k, refWordR k (e.sign * g.height k)), shift h (-(e.sign * g.height k))) :=
    N62_4.measurable_uniformStageGraph.comp (measurable_const.prodMk
      (N21_2.measurable_shift_eval.comp (measurable_const.prodMk measurable_id)))
  obtain ⟨hL, hR, -⟩ := refPair_ae_facts hk hd
  have hin : ∀ᵐ x ∂((refWordL k (e.sign * g.height k)).field k).restrict E,
      InnerStage (N62_4.uniformStageGraph ((k, refWordL k (e.sign * g.height k)), x)) ∧
      InnerStage (N62_4.uniformStageGraph
        ((k, refWordR k (e.sign * g.height k)), shift x (-(e.sign * g.height k)))) ∧
      ContinuousOn (f x) H := by
    filter_upwards [hr] with x hx
    obtain ⟨-, -, -, -, hdiff, -, -, -, a1, a2, a3, a4, a5, a6, a7, b1, b2, b3, b4, b5, b6, b7, -⟩ := hx
    exact ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, ⟨b1, b2, b3, b4, b5, b6, b7⟩, hdiff.continuousOn⟩
  have s1 := no_return_side hk hd .right hcB
    (A := fun h => N62_4.uniformStageGraph ((k, refWordL k (e.sign * g.height k)), h))
    (by filter_upwards [hL, hR] with x x1 x2; exact ⟨x1, x2⟩) hE hm hin
    (tL : ℝ).toNNReal (tR : ℝ).toNNReal hdeter hK
  have s2 := no_return_side hk hd .left hcA
    (A := fun h => N62_4.uniformStageGraph
      ((k, refWordR k (e.sign * g.height k)), shift h (-(e.sign * g.height k))))
    (by filter_upwards [hL, hR] with x x1 x2; exact ⟨x2, x1⟩) hE hm
    (hin.mono fun x hx => ⟨hx.2.1, hx.1, hx.2.2⟩)
    (tR : ℝ).toNNReal (tL : ℝ).toNNReal (fun x hx y hy h1 h2 => hdeter x hx y hy h2 h1) hK
  have hval : ∀ {S : Stage}, InnerStage S → ∀ u ∈ Ioo (0 : ℝ) 1, value (S.path.run u) ∈ H := by
    intro S hS u hu
    obtain ⟨w, hw, hwe⟩ := hS.2.2.2.2.2.2 hu
    rw [← hwe]
    exact hw
  unfold NoReturn refLaw
  filter_upwards [s1, s2, hin] with h h1 h2 hi n u hu v hv huv hfree
  have hvu := congrArg value huv
  cases e
  · refine ⟨h2 n g.α u hu ⟨v, Ioo_subset_Icc_self hv, huv.symm⟩ fun hc => hfree ?_,
      h1 n g.β v hv ⟨u, Ioo_subset_Icc_self hu, huv⟩ fun hc => hfree ?_⟩
    · exact inter_subset_fillH ⟨hval hi.2.1 u hu, Or.inl hc⟩
    · rw [hvu]
      exact inter_subset_fillH ⟨hval hi.1 v hv, Or.inr hc⟩
  · refine ⟨h1 n g.α u hu ⟨v, Ioo_subset_Icc_self hv, huv.symm⟩ fun hc => hfree ?_,
      h2 n g.β v hv ⟨u, Ioo_subset_Icc_self hu, huv⟩ fun hc => hfree ?_⟩
    · exact inter_subset_fillH ⟨hval hi.1 u hu, Or.inr hc⟩
    · rw [hvu]
      exact inter_subset_fillH ⟨hval hi.2.1 v hv, Or.inl hc⟩

end IGBlueprint.Lib.N27_4
