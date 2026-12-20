import IGBlueprint.Lib.N22_1CollarWindows
import IGBlueprint.Lib.N22_1GroundPlateau

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint LQGMetric

/-- A single grounded cutoff equals one on the inner buffered region
and zero outside the outer buffered region, for every trace lying
inside the fixed compact exit window. -/
theorem exists_seam_plateau {K L : Set ℂ} (hK : IsCompact K) (hLK : L⊆K)
    {U : Window} {a b : ℝ} (ha : 0<a) (hab : a<b)
    (hBU : thickening b K⊆points U) :
    ∃ ψ : ℂ→ℝ,plateau L U ψ 1 ∧
      EqOn ψ 1 (thickening a K) ∧ EqOn ψ 0 (cthickening b K)ᶜ := by
  let W : Window := ⟨thickening b K,isOpen_thickening⟩
  obtain ⟨χ,_,hone⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D:=W)
    (hK.cthickening (r:=a)) (cthickening_subset_thickening' (ha.trans hab) hab K)
  refine ⟨χ,⟨χ.contDiff,χ.hasCompactSupport,χ.tsupport_subset.trans hBU,
    thickening a K,isOpen_thickening,hLK.trans (self_subset_thickening ha K),?_⟩,?_,?_⟩
  · exact fun x hx=>hone (thickening_subset_cthickening _ _ hx)
  · exact fun x hx=>hone (thickening_subset_cthickening _ _ hx)
  · intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun h=>hx (thickening_subset_cthickening _ _ (χ.tsupport_subset h)))

end IGBlueprint.Lib.N22_1
