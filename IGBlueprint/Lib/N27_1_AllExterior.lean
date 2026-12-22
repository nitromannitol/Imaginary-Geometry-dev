import IGBlueprint.Lib.N27_1_ShiftChart
import IGBlueprint.Lib.N27_1_CutLimit
import IGBlueprint.Lib.N27_1_WallExterior
import IGBlueprint.Lib.N27_1_BankWindow

/-! Node 27.1, card 246: the chart maps the half plane to the exterior of the ray. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric
open Q025
open TipCut

theorem AllExterior {b : PlaneRay} {s : ℝ} (hk : IsCompact (frontAt b s))
    (hh : frontAt b s ⊆ IGBlueprint.H)
    {q : ℂ} {d : ℝ} {U : Set Sph} {F : SphereMap}
    (hu : IsComp (half \ pt '' cutSet (frontAt b s) q d) U) (hf : Extended F half U)
    {y : ℝ} (hy : F (realPt y) = pt 0) (hz : (0 : ℂ) ∉ seg q d '' Icc 0 1) :
    DifferentiableOn ℂ (fun z => localCoord F z - Complex.I) IGBlueprint.H ∧
      InjOn (fun z => localCoord F z - Complex.I) IGBlueprint.H ∧
      MapsTo (fun z => localCoord F z - Complex.I) IGBlueprint.H (points (bankWindow b s)) ∧
      MapsTo (fun z => localCoord F z - Complex.I) IGBlueprint.H (b.exterior s) ∧
      Tendsto (fun z => localCoord F z - Complex.I) (𝓝[IGBlueprint.H] (y : ℂ))
        (𝓝 (-Complex.I)) := by
  obtain ⟨hc, hsub, hbw, hbw'⟩ := BankWindow hk hh
  obtain ⟨D, a, hD, hDV, _⟩ := ShiftChart hu hf hbw'
  have hm : MapsTo (fun z => localCoord F z - Complex.I) IGBlueprint.H (points (bankWindow b s)) :=
    fun z hz' => hDV (hD.2.mapsTo hz')
  have hlim : Tendsto (fun z => localCoord F z - Complex.I) (𝓝[IGBlueprint.H] (y : ℂ))
      (𝓝 (-Complex.I)) := by
    have h := (CutLimit hu hf hbw' (t := y) (z := 0) hy hz).2
    rwa [zero_sub] at h
  refine ⟨hD.1, hD.2.injOn, hm, ?_, hlim⟩
  refine WallExterior hc (fun z hz' => mem_aroundI.1 (hsub hz')) hD.1.continuousOn ?_ hlim
  rw [disjoint_left]
  rintro w ⟨z, hz', rfl⟩ hw
  have h := hm hz'
  rw [hbw] at h
  exact h.2 hw

end IGBlueprint.Lib.N27_1
