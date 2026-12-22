import IGBlueprint.Lib.N27_1_TipEnds
import IGBlueprint.Lib.N27_1_PointEnds
import IGBlueprint.Lib.N27_1_ArcFree
import IGBlueprint.Lib.N27_1_TwoFibers

/-! Node 27.1, card 243: the chart with the two marked ends and single fibers. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.SphereRiemann (HoloAt shiftH shiftH_pt)
open IGBlueprint.Lib.HydroBdry (mulH mulH_pt extended_comp isRegion_half' toPole_pt)
open IGBlueprint.Lib.SphereTopology (toPole)
open TipCut

theorem ChartEnds {K : Set ℂ} {q : ℂ} {d : ℝ} {U : Set Sph}
    (hu : IsComp (half \ pt '' cutSet K q d) U)
    (hk : IsCompact K) (hc : IsConnected K) (hl : SphereRiemann.LocConn K)
    (hH : K ⊆ IGBlueprint.H) {p : ℂ} (hp : p ∈ K) (hd : IsConnected (K \ {p}))
    (hq : q ∈ K) (hn : q ≠ p) (ha : ∀ t ∈ Ioc (0 : ℝ) 1, seg q d t ∉ K)
    (hb : (seg q d 1).re ≠ 0) (ht : pt p ∈ closure U) (hz : pt 0 ∈ closure U) (e : Side) :
    ∃ (F : SphereMap) (y : ℝ), Extended F half U ∧ y ∈ e.ray ∧
      F (realPt 0) = pt p ∧ F (realPt y) = pt 0 ∧
      soleFiber F half (pt p) ∧ soleFiber F half (pt 0) := by
  obtain ⟨F, x, y, hf, hxy, h0, h1⟩ := TipEnds hu hk hc hl hH hp hq ht hz
  obtain ⟨G, v, hG, hv, g0, g1⟩ := PointEnds hf hxy e
  have hqim : 0 < q.im := hH hq
  obtain ⟨a1, a2⟩ := ArcFree hp hn ha hb hqim
  obtain ⟨s1, s2⟩ := TwoFibers hu hG hk hc hH hp hd hq a1 a2
  exact ⟨G, v, hG, hv, g0.trans h0, g1.trans h1, s1, s2⟩

end IGBlueprint.Lib.N27_1
