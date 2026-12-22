import IGBlueprint.Lib.N27_1_ArcFree
import IGBlueprint.Lib.N27_1_FiniteCollar
import IGBlueprint.Lib.N27_1_CutLimit

/-! Node 27.1, card 78: boundary limits near both contacts. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib
open TipCut

theorem ChartLimits {K : Set ℂ} {q : ℂ} {d : ℝ} {U : Set Sph} {F : SphereMap}
    (hu : IsComp (half \ pt '' cutSet K q d) U) (hf : Extended F half U)
    {V : Window} (hv : points V = {z : ℂ | z + Complex.I ∈ IGBlueprint.H \ K})
    {p : ℂ} {x y : ℝ} (hx : F (realPt x) = pt p) (hy : F (realPt y) = pt 0)
    (hp : p ∈ K) (hn : q ≠ p) (ha : ∀ t ∈ Ioc (0 : ℝ) 1, seg q d t ∉ K)
    (hb : (seg q d 1).re ≠ 0) (hq : 0 < q.im) :
    (∀ᶠ t in 𝓝 x, (fun t : ℝ => ∃ w ∉ points V, Tendsto (fun z => localCoord F z - Complex.I)
        (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 w)) t) ∧
    (∀ᶠ t in 𝓝 y, (fun t : ℝ => ∃ w ∉ points V, Tendsto (fun z => localCoord F z - Complex.I)
        (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 w)) t) := by
  have hfree := ArcFree hp hn ha hb hq
  have hc : IsCompact (seg q d '' Icc 0 1) := isCompact_Icc.image (continuous_seg q d)
  constructor
  · filter_upwards [FiniteCollar hf hx hc hfree.1] with t ht
    obtain ⟨z, hz, he⟩ := ht
    exact ⟨z - Complex.I, CutLimit hu hf hv he hz⟩
  · filter_upwards [FiniteCollar hf hy hc hfree.2] with t ht
    obtain ⟨z, hz, he⟩ := ht
    exact ⟨z - Complex.I, CutLimit hu hf hv he hz⟩

end IGBlueprint.Lib.N27_1
