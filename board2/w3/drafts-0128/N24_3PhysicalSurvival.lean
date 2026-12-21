import IGBlueprint.Lib.N24_3ActualBankExtension
import IGBlueprint.Lib.N24_3PhysicalCollarEnergy

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3

/-- The physical chart maps the whole surviving domain, including
the unbounded exterior portions outside the smaller ambient
interface. The connected complement of the interface contains no
filled pockets. -/
theorem actual_chart_exterior_iff {c : InteriorChart} (hc : c.good)
    {e y : PlaneRay} {s t : ℝ} (W : ℂ≃ₜℂ)
    {O : Set ℂ} (hOU : O⊆points c.U) (hOconn : IsPreconnected (pt '' O)ᶜ)
    (hWF : EqOn W c.f O) (hKO : e.trace s⊆O)
    (htrace : W '' e.trace s=y.trace t) {w : ℂ} (hw : w∈points c.U) :
    w∈e.exterior s ↔ c.f w∈y.exterior t := by
  have hExt := unboundedComp_chart_image (K:=e.trace s) (W:=W) (f:=W) (fun _ _=>rfl)
  rw [htrace] at hExt
  have hOWconn : IsPreconnected (pt '' (W '' O))ᶜ := by
    have h := hOconn.image W.onePointCongr W.onePointCongr.continuous.continuousOn
    rwa [W.onePointCongr.image_compl,image_image,show (fun x=>W.onePointCongr (pt x))=pt∘W from rfl,←image_image] at h
  by_cases h : w∈O
  · rw [←hWF h]
    change pt w∈unboundedComp (e.trace s)↔W.onePointCongr (pt w)∈unboundedComp (y.trace t)
    rw [←hExt]
    exact W.onePointCongr.injective.mem_set_image.symm
  · have hp : w∈e.exterior s := by
      by_contra hn
      exact h (pockets_inside_interface hKO hOconn hn)
    have h' : c.f w∉W '' O := by
      rintro ⟨z,hz,heq⟩
      rw [hWF hz] at heq
      exact h ((chart_bijections hc).1.2.injOn (hOU hz) hw heq ▸ hz)
    have hp' : c.f w∈y.exterior t := by
      by_contra hn
      exact h' (pockets_inside_interface (htrace ▸ image_mono hKO) hOWconn hn)
    exact ⟨fun _=>hp',fun _=>hp⟩

/-- The trace itself and every surviving point are read by the
chart bijection on the physical windows. -/
theorem actual_chart_survival_iff {c : InteriorChart} (hc : c.good)
    {e y : PlaneRay} {s t : ℝ} (W : ℂ≃ₜℂ)
    {O : Set ℂ} (hOU : O⊆points c.U) (hWF : EqOn W c.f O)
    (hKO : e.trace s⊆O) (htrace : W '' e.trace s=y.trace t)
    {w : ℂ} (hw : w∈points c.U) :
    w∈e.outside s ↔ c.f w∈y.outside t := by
  have he : c.f '' e.trace s=y.trace t := by
    rw [←htrace]
    exact image_congr (fun z hz=>(hWF (hKO hz)).symm)
  unfold PlaneRay.outside
  apply not_congr
  rw [←he]
  exact ⟨fun h=>mem_image_of_mem _ h,fun ⟨z,hz,heq⟩=>
    (chart_bijections hc).1.2.injOn (hOU (hKO hz)) hw heq ▸ hz⟩

end IGBlueprint.Lib.N24_3
