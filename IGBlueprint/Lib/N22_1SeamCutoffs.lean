import IGBlueprint.Lib.N22_1SeamPlateau

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric TopologicalSpace
open LQGMetric
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- A compactly supported plateau has its entire support inside the
larger buffered window, and equals one on the smaller window. -/
theorem exists_supported_seam_plateau {K L : Set ℂ} (hK : IsCompact K) (hLK : L⊆K)
    {U : Window} {a b : ℝ} (ha : 0<a) (hab : a<b)
    (hBU : thickening b K⊆points U) :
    ∃ ψ : ℂ→ℝ,plateau L U ψ 1 ∧
      EqOn ψ 1 (thickening a K) ∧ tsupport ψ⊆thickening b K := by
  let W : Window := ⟨thickening b K,isOpen_thickening⟩
  obtain ⟨χ,_,hone⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D:=W)
    (hK.cthickening (r:=a)) (cthickening_subset_thickening' (ha.trans hab) hab K)
  refine ⟨χ,⟨χ.contDiff,χ.hasCompactSupport,χ.tsupport_subset.trans hBU,
    thickening a K,isOpen_thickening,hLK.trans (self_subset_thickening ha K),?_⟩,?_,χ.tsupport_subset⟩
  · exact fun x hx=>hone (thickening_subset_cthickening _ _ hx)
  · exact fun x hx=>hone (thickening_subset_cthickening _ _ hx)

end IGBlueprint.Lib.N22_1
