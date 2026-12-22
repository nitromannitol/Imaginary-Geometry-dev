import IGBlueprint.Lib.N27_1TipCut
import IGBlueprint.Lib.N15_3Access

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open TipCut

/-- The complement of the slit window: the lower side together with the cut set. -/
def closedCut (K : Set ℂ) (q : ℂ) (d : ℝ) := halfᶜ ∪ pt '' cutSet K q d

/-- Removing the tip leaves the closed cut connected (27.1, card 233). -/
theorem OpenTip {K : Set ℂ} {q : ℂ} {d : ℝ} {p : ℂ} (hc : IsConnected (K \ {p})) (hh : p ∈ IGBlueprint.H)
    (hq : q ∈ K) (hn : q ≠ p) (ha : p ∉ seg q d '' Icc 0 1) :
    IsConnected (closedCut K q d \ {pt p}) := by
  have hfoot : (seg q d 1).im = 0 := seg_one_im q d
  have hcut : cutSet K q d \ {p} = (K \ {p}) ∪ seg q d '' Icc 0 1 := by
    show (K ∪ seg q d '' Icc 0 1) \ {p} = _
    rw [union_sdiff_distrib, sdiff_singleton_eq_self ha]
  have hS : IsConnected (seg q d '' Icc 0 1) :=
    (isConnected_Icc zero_le_one).image _ (continuous_seg q d).continuousOn
  have hKS : IsConnected (cutSet K q d \ {p}) := by
    rw [hcut]
    exact hc.union ⟨q, ⟨hq, hn⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, seg_zero q d⟩⟩ hS
  have hT : IsConnected (pt '' cutSet K q d \ {pt p}) := by
    have h : pt '' cutSet K q d \ {pt p} = pt '' (cutSet K q d \ {p}) := by
      have hinj : Function.Injective pt := OnePoint.coe_injective
      rw [image_sdiff hinj, image_singleton]
    rw [h]
    exact hKS.image _ OnePoint.continuous_coe.continuousOn
  have hp : pt p ∉ halfᶜ := fun h => by
    have h1 := N15_3Acc.mem_compl_half.1 h
    have h2 : 0 < p.im := hh
    linarith
  have heq : closedCut K q d \ {pt p} = halfᶜ ∪ (pt '' cutSet K q d \ {pt p}) := by
    show (halfᶜ ∪ pt '' cutSet K q d) \ {pt p} = _
    rw [union_sdiff_distrib, sdiff_singleton_eq_self hp]
  rw [heq]
  refine N15_3Acc.isConnected_compl_half.union ?_ hT
  have hf : seg q d 1 ∈ seg q d '' Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  refine ⟨pt (seg q d 1), N15_3Acc.mem_compl_half.2 hfoot.le,
    ⟨seg q d 1, Or.inr hf, rfl⟩, fun h => ?_⟩
  exact ha (OnePoint.coe_injective h ▸ hf)

end IGBlueprint.Lib.N27_1
