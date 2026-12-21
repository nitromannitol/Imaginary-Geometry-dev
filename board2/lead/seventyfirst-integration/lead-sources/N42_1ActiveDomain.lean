import IGBlueprint.Lib.N42_1LiveChart
import IGBlueprint.Lib.N4_1CapDisjoint
import IGBlueprint.Lib.N4_5K

/-! The actual live chart separates the unbounded active domain from
all other surviving open pieces. The closed chart image is compact;
its boundary can meet the ambient half-plane only on the old trace. -/

set_option autoImplicit false
noncomputable section

open Set Topology
open scoped Classical

namespace IGBlueprint.Lib.N42_1ActiveDomain

open N42_1LiveChart N42_1RayProfile

/-- The finite coordinate of an interior chart value is exact. -/
theorem active_pt {c : Cursor} (hp : N42_1RayProfile.Profile c) {z : ℂ} (hz : z∈H) :
    pt (localCoord c.chart z)=c.chart (pt z) := by
  obtain ⟨v,hv,hv'⟩ := hp.1 (show pt z∈half from ⟨z,hz,rfl⟩)
  change pt (value (c.chart (pt z))) = c.chart (pt z)
  rw [←hv']
  rfl

/-- Holomorphicity of live physical charts is preserved by the actual
composition with any holomorphic interior inverse. -/
theorem chart_comp_holomorphic {F G : SphereMap} (hF : DifferentiableOn ℂ (localCoord F) H)
    (hG : DifferentiableOn ℂ (localCoord G) H) (hGhalf : MapsTo G half half) :
    DifferentiableOn ℂ (localCoord (F∘G)) H := by
  have hm : MapsTo (localCoord G) H H := by
    intro z hz
    obtain ⟨v,hv,hv'⟩ := hGhalf (show pt z∈half from ⟨z,hz,rfl⟩)
    change value (G (pt z))∈H
    rw [←hv']
    exact hv
  apply (hF.comp hG hm).congr
  intro z hz
  obtain ⟨v,hv,hv'⟩ := hGhalf (show pt z∈half from ⟨z,hz,rfl⟩)
  change value (F (G (pt z))) = value (F (pt (value (G (pt z)))))
  rw [←hv']
  rfl

/-- The old physical half-plane minus its trace is the disjoint union
of the active conformal image and an open passive window. -/
theorem active_passive {c : Cursor} (hc : LiveChart c) (hp : N42_1RayProfile.Profile c)
    (hd : DifferentiableOn ℂ (localCoord c.chart) H) :
    ∃ C D : Window, C ≤ hWin ∧ D ≤ hWin ∧ Disjoint (points C) (points D) ∧
      H \ c.past.finiteTrace=points C∪points D ∧
      SupercriticalConformalCovariance.IsConformalBijection (localCoord c.chart) H (points C) := by
  let f := localCoord c.chart
  have hI : InjOn f H := by
    intro z hz w hw he
    apply OnePoint.coe_injective
    exact hc.injective ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩ ((active_pt hp hz).symm.trans ((congrArg pt he).trans (active_pt hp hw)))
  let C : Window := ⟨f '' H,QuantumZipper.CA.isOpen_image_of_injOn' QuantumZipper.isOpen_H hd hI⟩
  let S := c.chart '' closure half
  have hS : IsCompact S := isClosed_closure.isCompact.image_of_continuousOn hc.continuous
  let D : Window := ⟨(H \ c.past.finiteTrace) \ (pt ⁻¹' S),
    (N4_5K.offTr c.past).isOpen.sdiff (hS.isClosed.preimage OnePoint.continuous_coe)⟩
  have hC : points C ⊆ H \ c.past.finiteTrace := by
    intro z hz
    change z∈f '' H at hz
    obtain ⟨w,hw,rfl⟩ := hz
    have hHalf : c.chart (pt w) ∈ half := hp.1 ⟨w,hw,rfl⟩
    refine ⟨?_,?_⟩
    · rw [←active_pt hp hw] at hHalf
      exact N17_2Chart.mem_half.1 hHalf
    · intro h
      apply hc.free (pt w) (show pt w∈half from ⟨w,hw,rfl⟩)
      change pt (f w)∈c.past.trace at h
      rwa [←active_pt hp hw]
  have hCD : Disjoint (points C) (points D) := by
    apply Set.disjoint_left.2
    intro z hz hD
    change z∈f '' H at hz
    obtain ⟨w,hw,rfl⟩ := hz
    exact hD.2 ⟨pt w,subset_closure ⟨w,hw,rfl⟩,(active_pt hp hw).symm⟩
  refine ⟨C,D,hC.trans sdiff_subset,sdiff_subset.trans sdiff_subset,hCD,?_,?_⟩
  · apply subset_antisymm _ (union_subset hC sdiff_subset)
    intro z hz
    by_cases h : pt z∈S
    · left
      change z∈f '' H
      obtain ⟨p,hpC,hpZ⟩ := h
      rcases N1_1.mem_cl_cases hpC with hpole|⟨w,hw,hpw⟩
      · rw [hpole,hc.infinity] at hpZ
        exact False.elim (OnePoint.infty_ne_coe _ hpZ)
      · by_cases hwH : w∈H
        · exact ⟨w,hwH,OnePoint.coe_injective ((active_pt hp hwH).trans (by rw [←hpw];exact hpZ))⟩
        · have him : w.im=0 := le_antisymm (le_of_not_gt hwH) hw
          have he : w=(w.re:ℂ) := Complex.ext (by simp) (by simp [him])
          by_cases hzero : w.re=0
          · have hroot : p=realPt 0 := by rw [hpw,he,hzero];rfl
            rw [hroot,hc.tip] at hpZ
            apply False.elim
            apply hz.2
            change pt z∈c.past.trace
            rw [←hpZ]
            exact N9_8.run_mem_trace c.past 1
          · obtain ⟨s,hs⟩ := N42_1HeightInvariant.exists_side_ray hzero
            have hreal : p=realPt w.re := by rw [hpw,he];rfl
            have hfree : c.chart (realPt w.re)∉c.past.trace := by rw [←hreal,hpZ];exact hz.2
            obtain ⟨y,hy,hyEq,-⟩ := hp.2.2.1 s w.re hs hfree
            rw [←hreal,hpZ] at hyEq
            have hyz : z=(y:ℂ) := OnePoint.coe_injective hyEq
            apply False.elim
            have hH : (0:ℝ)<z.im := hz.1
            rw [hyz,Complex.ofReal_im] at hH
            exact lt_irrefl _ hH
    · right
      exact ⟨hz,h⟩
  · exact ⟨hd,⟨fun z hz=>⟨z,hz,rfl⟩,hI,fun z hz=>hz⟩⟩

end IGBlueprint.Lib.N42_1ActiveDomain

#print axioms IGBlueprint.Lib.N42_1ActiveDomain.active_pt
#print axioms IGBlueprint.Lib.N42_1ActiveDomain.chart_comp_holomorphic
#print axioms IGBlueprint.Lib.N42_1ActiveDomain.active_passive
