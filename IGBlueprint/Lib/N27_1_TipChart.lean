import IGBlueprint.Lib.N27_1_TipEnds
import IGBlueprint.Lib.N27_1_ShiftChart
import IGBlueprint.Lib.N27_1_ChartLimits
import IGBlueprint.Lib.N27_1_BankAxis
import IGBlueprint.Lib.N27_1_PatchObs
import IGBlueprint.Lib.N27_1_TipGreen

/-! Node 27.1, card 87: the chart data of the slit window. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

def tipChartData (b : PlaneRay) : Prop :=
  let V := tipWindow b
  ∃ (obs : Window) (f : ℂ → ℂ) (a : ℂ → ℝ) (D : Set ℂ) (x y : ℝ),
    Greenian V ∧ SupercriticalConformalCovariance.IsConformalBijection f IGBlueprint.H D ∧
    D ⊆ points V ∧ Lift IGBlueprint.H f a ∧
    IsRegion (points obs) ∧ IsCompact (closure (points obs)) ∧ points obs ⊆ IGBlueprint.H ∧
    x ≠ y ∧ x ∈ interior (Corridor.mk hWin obs x y f a).contacts ∧
    y ∈ interior (Corridor.mk hWin obs x y f a).contacts ∧
    (∀ u ∈ (Corridor.mk hWin obs x y f a).contacts, ∃ r : ℝ, 0 < r ∧
      ∀ t ∈ Ioo (u - r) (u + r), ∃ q' ∉ points V, Tendsto f (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 q')) ∧
    Tendsto f (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 (tipPoint b - Complex.I)) ∧
    Tendsto f (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 (-Complex.I)) ∧
    ∀ᶠ t : ℝ in 𝓝 y, ∃ r : ℝ, Tendsto f (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 ((r : ℂ) - Complex.I))

theorem TipChart {b : PlaneRay} (hb : tipAccess b) :
    tipChartData b := by
  have hV := TipWindow hb
  have hG := TipGreen hb
  obtain ⟨hc, hcon, hl, hH, hpK, -, q, d, U, hqK, hqp, hq, hseg, hre, hU, hpU, h0U⟩ := hb
  obtain ⟨F, x, y, hF, hxy, hx, hy⟩ := TipEnds hU hc hcon hl hH hpK hqK hpU h0U
  obtain ⟨D, a, hbij, hsub, hlift⟩ := ShiftChart hU hF hV
  obtain ⟨hex, hey⟩ := ChartLimits hU hF hV hx hy hpK hqp hseg hre hq
  obtain ⟨obs, hreg, hcpt, hobsH, hxi, hyi, hall⟩ :=
    PatchObs hex hey (fun z => localCoord F z - Complex.I) a
  have hlim : ∀ (t : ℝ) (w : ℂ), F (realPt t) = pt w →
      Tendsto (fun z => localCoord F z - Complex.I) (𝓝[IGBlueprint.H] (t : ℂ))
        (𝓝 (w - Complex.I)) := fun t w h =>
    (tendsto_localCoord_of_continuousWithinAt
      (hF.2 _ (frontier_subset_closure (N17_2Far.pt_real_mem t))) h).sub_const Complex.I
  refine ⟨obs, fun z => localCoord F z - Complex.I, a, D, x, y, hG, hbij, hsub, hlift, hreg,
    hcpt, hobsH, hxy, hxi, hyi, hall, hlim x _ hx, ?_, ?_⟩
  · rw [← zero_sub]
    exact hlim y 0 hy
  · refine (BankAxis hU hF hy hc hH hre hq).mono fun t ht => ?_
    obtain ⟨r, hr⟩ := ht
    exact ⟨r, hlim t r hr⟩

end IGBlueprint.Lib.N27_1
