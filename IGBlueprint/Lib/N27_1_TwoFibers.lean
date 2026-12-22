import IGBlueprint.Lib.N27_1_OpenTip
import IGBlueprint.Lib.N27_1_HalfFiber

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open TipCut HydroBdry

/-- The tip and the origin each have one preimage in the slit window (27.1, card 236). -/
theorem TwoFibers {K : Set ℂ} {q : ℂ} {d : ℝ} {U : Set Sph} {F : SphereMap}
    (hu : IsComp (half \ pt '' cutSet K q d) U) (hf : Extended F half U)
    (hk : IsCompact K) (hc : IsConnected K) (hH : K ⊆ IGBlueprint.H)
    {p : ℂ} (hp : p ∈ K) (hd : IsConnected (K \ {p})) (hq : q ∈ K)
    (ha : p ∉ seg q d '' Icc 0 1) (hz : (0 : ℂ) ∉ seg q d '' Icc 0 1) :
    soleFiber F half (pt p) ∧ soleFiber F half (pt 0) := by
  have hT : IsClosed (pt '' cutSet K q d) :=
    ((isCompact_cutSet hk q d).image OnePoint.continuous_coe).isClosed
  have hF : IsClosed (closedCut K q d) := N15_3Acc.isClosed_compl_half.union hT
  have hcompl : (closedCut K q d)ᶜ = half \ pt '' cutSet K q d := by
    ext x
    simp only [closedCut, mem_compl_iff, mem_union, not_or, not_not, Set.mem_sdiff]
  have hUF : IsComp (closedCut K q d)ᶜ U := by rw [hcompl]; exact hu
  have hf0 : seg q d 1 ∈ seg q d '' Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hn : q ≠ p := fun h =>
    ha ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [seg_zero, h]⟩
  constructor
  · exact HalfFiber hF hUF hf (Or.inr ⟨p, Or.inl hp, rfl⟩) (OpenTip hd (hH hp) hq hn ha)
  · have h0 : (0 : ℂ) ∉ cutSet K q d := by
      rintro (h | h)
      · have h1 : (0 : ℝ) < (0 : ℂ).im := hH h
        simp at h1
      · exact hz h
    have h0c : pt 0 ∈ halfᶜ := N15_3Acc.mem_compl_half.2 (by simp)
    refine HalfFiber hF hUF hf (Or.inl h0c) ?_
    have h0T : pt 0 ∉ pt '' cutSet K q d := fun ⟨z, hz', e⟩ =>
      h0 (OnePoint.coe_injective e ▸ hz')
    have heq : closedCut K q d \ {pt 0} = (halfᶜ \ {realPt 0}) ∪ pt '' cutSet K q d := by
      have hr : realPt 0 = pt 0 := by rw [realPt, Complex.ofReal_zero]
      show (halfᶜ ∪ pt '' cutSet K q d) \ {pt 0} = _
      rw [union_sdiff_distrib, sdiff_singleton_eq_self h0T, hr]
    rw [heq]
    refine (N15_3Acc.isConnected_compl_half_diff 0).union ?_
      ((isConnected_cutSet hc hq d).image _ OnePoint.continuous_coe.continuousOn)
    refine ⟨pt (seg q d 1), ⟨N15_3Acc.mem_compl_half.2 (seg_one_im q d).le, fun h => ?_⟩,
      ⟨seg q d 1, Or.inr hf0, rfl⟩⟩
    have h' : seg q d 1 = ((0 : ℝ) : ℂ) := OnePoint.coe_injective h
    rw [Complex.ofReal_zero] at h'
    exact hz (h' ▸ hf0)

end IGBlueprint.Lib.N27_1
