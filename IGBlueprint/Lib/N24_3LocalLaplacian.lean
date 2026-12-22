import IGBlueprint.Lib.N24_3WeakSource
import IGBlueprint.Lib.N37_3Carry

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory InnerProductSpace Laplacian
namespace IGBlueprint.Lib.N24_3
open IGBlueprint

/-- The normalized Laplacian transforms with the physical conformal
Jacobian even for a mean smooth only on the surviving open set. -/
theorem negLap_comp_local {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    {f : ℂ→ℝ} {G : ℂ→ℂ} (hf : ContDiffOn ℝ 2 f U)
    (hG : DifferentiableOn ℂ G V) (hmap : MapsTo G V U)
    {z : ℂ} (hz : z∈V) :
    negLap (f∘G) z=‖deriv G z‖^2*negLap f (G z) := by
  obtain ⟨χ,hχd,_,_,hχU,hχ1⟩ := QuantumZipper.FrozenMart.exists_cutoff_of_isCompact
    (isCompact_singleton (x:=G z)) hU (singleton_subset_iff.2 (hmap hz))
  let F := fun w=>χ w*f w
  have hF : ContDiff ℝ 2 F := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w∈U
    · exact (hχd.contDiffAt.of_le (by norm_num)).mul (hf.contDiffAt (hU.mem_nhds hw))
    · have hnot : w∉tsupport χ := fun h=>hw (hχU h)
      apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hnot] with v hv
      change χ v*f v=0
      rw [hv,Pi.zero_apply,zero_mul]
  have hEq : F=ᶠ[𝓝 (G z)] f := by
    filter_upwards [hχ1 (G z) (mem_singleton _)] with w hw
    simp [F,hw]
  have hComp : F∘G=ᶠ[𝓝 z] f∘G := hEq.comp_tendsto
    (hG.differentiableAt (hV.mem_nhds hz)).continuousAt.tendsto
  have hGc : ContDiffOn ℝ 2 G V := (hG.contDiffOn hV).restrict_scalars ℝ
  have hfC := (hf.contDiffAt (hU.mem_nhds (hmap hz))).comp z (hGc.contDiffAt (hV.mem_nhds hz))
  rw [N22_1.negLap_eq_at hfC,N22_1.negLap_eq_at (hf.contDiffAt (hU.mem_nhds (hmap hz))),
    ←(laplacian_congr_nhds hComp).eq_of_nhds,←(laplacian_congr_nhds hEq).eq_of_nhds]
  erw [N37_3Cy.laplacian_comp_holo_at hV hF hG hz]
  ring

end IGBlueprint.Lib.N24_3
