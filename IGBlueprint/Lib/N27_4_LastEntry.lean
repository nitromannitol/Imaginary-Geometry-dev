import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

set_option autoImplicit false

open Set Metric

namespace IGBlueprint.Lib.N27_4

/-- After its last visit to the circle of radius `r`, a curve ending in the closed disk
stays in the disk and keeps its distance from the pole. -/
theorem last_entry_in_base {c : ℝ → ℂ} {x p : ℂ} {u r δ : ℝ}
    (hu : 0 ≤ u) (hc : ContinuousOn c (Icc 0 u))
    (h0 : r < dist (c 0) x) (h1 : dist (c u) x ≤ r)
    (hp : ∀ t ∈ Icc 0 u, δ ≤ dist (c t) p) :
    ∃ s ∈ Icc 0 u, dist (c s) x = r ∧
      MapsTo c (Icc s u) (closedBall x r \ ball p δ) := by
  have hf : ContinuousOn (fun t => dist (c t) x) (Icc 0 u) := (continuous_id.dist continuous_const).comp_continuousOn hc
  set D : Set ℝ := Icc 0 u ∩ (fun t => dist (c t) x) ⁻¹' {r} with hDdef
  have hDc : IsCompact D :=
    isCompact_Icc.of_isClosed_subset
      (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hDne : D.Nonempty := by
    obtain ⟨s, hs, hsr⟩ := intermediate_value_Icc' hu hf ⟨h1, h0.le⟩
    exact ⟨s, hs, hsr⟩
  obtain ⟨s, ⟨hsI, hsr⟩, hmax⟩ := hDc.exists_isGreatest hDne
  refine ⟨s, hsI, hsr, fun t ht => ?_⟩
  have htI : t ∈ Icc 0 u := ⟨hsI.1.trans ht.1, ht.2⟩
  refine ⟨mem_closedBall.2 ?_, fun h => (mem_ball.1 h).not_ge (hp t htI)⟩
  by_contra hgt
  rw [not_le] at hgt
  obtain ⟨v, hv, hvr⟩ := intermediate_value_Icc' ht.2
    (hf.mono (Icc_subset_Icc_left htI.1)) ⟨h1, hgt.le⟩
  have hvs : v ≤ s := hmax ⟨⟨htI.1.trans hv.1, hv.2⟩, hvr⟩
  have hvt : v = t := le_antisymm (hvs.trans ht.1) hv.1
  rw [hvt] at hvr
  exact hgt.ne' hvr

end IGBlueprint.Lib.N27_4
