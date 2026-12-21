import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.Convex

/-! A continuous moving map sending a compact spatial interval into
an open chart sends a slightly thickened interval there throughout
a short relative time neighborhood. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N4_1

theorem mapsTo_local_tube {α β : Type} [PseudoMetricSpace α] [TopologicalSpace β] {J : Set ℝ} {O K : Set α} {U : Set β} (hO : IsOpen O) (hK : IsCompact K)
    (hKO : K ⊆ O) {f : ℝ × α → β} (hf : ContinuousOn f (J ×ˢ O))
    (hU : IsOpen U) {t : ℝ} (ht : t ∈ J) (hmap : ∀ z ∈ K, f (t,z) ∈ U) :
    ∃ ε > 0, thickening ε K ⊆ O ∧
      MapsTo f ((J ∩ ball t ε) ×ˢ thickening ε K) U := by
  obtain ⟨V,hV,heq⟩ := continuousOn_iff'.1 hf U hU
  let C := ({t} : Set ℝ) ×ˢ K
  have hCV : C ⊆ V := by
    rintro ⟨s,z⟩ ⟨hs,hz⟩
    have he : s = t := hs
    subst s
    have h : (t,z) ∈ f ⁻¹' U ∩ (J ×ˢ O) := ⟨hmap z hz,ht,hKO hz⟩
    rw [heq] at h
    exact h.1
  have hCc : IsCompact C := isCompact_singleton.prod hK
  obtain ⟨ε,hε,hεV⟩ := hCc.exists_thickening_subset_open hV hCV
  obtain ⟨η,hη,hηO⟩ := hK.exists_thickening_subset_open hO hKO
  let r := min ε η
  have hr : 0 < r := lt_min hε hη
  have hrO : thickening r K ⊆ O := (thickening_mono (min_le_right _ _) K).trans hηO
  refine ⟨r,hr,hrO,?_⟩
  rintro ⟨s,z⟩ ⟨⟨hs,hsb⟩,hz⟩
  obtain ⟨w,hw,hdw⟩ := Metric.mem_thickening_iff.1 hz
  have hp : (s,z) ∈ thickening ε C := Metric.mem_thickening_iff.2 ⟨(t,w),⟨rfl,hw⟩,by
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨(show dist s t < r from hsb).trans_le (min_le_left _ _),hdw.trans_le (min_le_left _ _)⟩⟩
  have hp' : (s,z) ∈ V ∩ (J ×ˢ O) := ⟨hεV hp,hs,hrO hz⟩
  rw [← heq] at hp'
  exact hp'.1

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.mapsTo_local_tube
