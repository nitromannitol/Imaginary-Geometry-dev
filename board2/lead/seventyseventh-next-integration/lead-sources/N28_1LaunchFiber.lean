import IGBlueprint.Lib.N23_1DiskAccess
import IGBlueprint.Lib.N23_1AccessAtCut
import IGBlueprint.Lib.N30_1DiskFiber
import IGBlueprint.Lib.N23_1FiniteAccess

/-! Finite access to the original launch after a simple initial slit.
The outside of the disk and the punctured simple slit have a finite
preconnected cover, so all possible source-circle accesses are polar
for the fresh one-force radial evolution. -/

set_option autoImplicit false
noncomputable section
open Set Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N28_1LaunchFiber
open N23_1 SphereTopology N30_1DiskFiber

/-- A simple generated initial trace gives finitely many boundary
accesses to its original launch. -/
theorem finite_access_of_simple {W : Angle} {s : ℝ≥0} (hW : Continuous W)
    (hg : diskGenerated W s) (hc : ContinuousOn (radialTip W) (Icc 0 s))
    (hI : InjOn (radialTip W) (Icc 0 s)) (hzero : diskGenerated W 0) :
    (accesses (pt ∘ radialInv W s ∘ value) (pt (cis (W 0)))).Finite := by
  let y := cis (W 0)
  have hy : y∈circle := SectorSeparation.cis_mem_circle _
  let K := radialTip W '' Icc 0 s
  let F : Region := discᶜ ∪ pt '' K
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hc
  have hF : IsClosed F := SphereRiemann.isRegion_disc.1.isClosed_compl.union (hK.image OnePoint.continuous_coe).isClosed
  have hFc : Fᶜ=disc \ pt '' K := by ext z;simp [F,Set.mem_sdiff]
  have hcomp : IsComp Fᶜ (pt '' radialDomain W s) := by
    rw [hFc]
    exact isComp_image_disk (RadGen.zero_mem_radialDomain (RadSew.contW hW s)) hg.2.2.2.2.2
  have hf := extended_radialInv hW hg
  let B := (pt ∘ radialTip W) '' Ioc 0 s
  have hB : IsPreconnected B :=
    isPreconnected_Ioc.image _ (OnePoint.continuous_coe.comp_continuousOn (hc.mono Ioc_subset_Icc_self))
  have h0 : radialTip W 0=y := radialTip_at_zero hzero
  have hKdiff : pt '' K \ {pt y}=B := by
    ext z
    constructor
    · rintro ⟨⟨_,⟨r,hr,rfl⟩,rfl⟩,hne⟩
      have hr0 : 0<r := lt_of_le_of_ne hr.1 (fun he=>hne (by rw [←he,h0];rfl))
      exact ⟨r,⟨hr0,hr.2⟩,rfl⟩
    · rintro ⟨r,hr,rfl⟩
      refine ⟨⟨radialTip W r,⟨r,⟨hr.1.le,hr.2⟩,rfl⟩,rfl⟩,?_⟩
      intro he
      have hEq : radialTip W r=radialTip W 0 := by rw [h0];exact OnePoint.coe_injective he
      exact hr.1.ne' (hI ⟨hr.1.le,hr.2⟩ ⟨le_rfl,zero_le⟩ hEq)
  let E : Bool→Set Sph := fun i=>if i then discᶜ \ {pt y} else B
  have hE (i : Bool) : IsPreconnected (E i) := by
    cases i
    · exact hB
    · exact (isConnected_compl_disc_diff hy).isPreconnected
  have hcover : F \ {pt y}=⋃ i,E i := by
    rw [show F=discᶜ∪pt '' K from rfl,union_sdiff_distrib,hKdiff]
    ext z
    constructor
    · rintro (h|h)
      · exact mem_iUnion.2 ⟨true,h⟩
      · exact mem_iUnion.2 ⟨false,h⟩
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.1 h
      cases i
      · exact Or.inr hi
      · exact Or.inl hi
  have hfin := finite_componentsOf_of_cover E hE hcover
  exact encard_lt_top_iff.1 ((SectorSeparation.accesses_le hF hcomp hf (pt y) hfin).trans_lt hfin.encard_lt_top)

/-- After a positive simple past, no fresh radial continuation from its
actual driver can visit the original launch through the old chart. -/
theorem ae_no_launch_through_simple {W : Angle} {s : ℝ≥0} (hs : 0 < s) (hW : Continuous W)
    (hg : ∀ r ≤ s,diskGenerated W r) (hc : ContinuousOn (radialTip W) (Icc 0 s))
    (hI : InjOn (radialTip W) (Icc 0 s)) {q ρ μ x : ℝ} (hq : flowing q) (hρ : -2<ρ)
    (hx : x∈Icc 0 (2*π)) :
    ∀ᵐ r∂OneRadial q ρ μ (W s) x,∀ t,radialInv W s (r.tip t)≠cis (W 0) := by
  let f := pt ∘ radialInv W s ∘ value
  have hfin := finite_access_of_simple hW (hg s le_rfl) hc hI (hg 0 zero_le)
  have hnot : pt (cis (W 0))∉pt '' radialDomain W s := by
    rintro ⟨z,hz,he⟩
    have h := mem_ball_zero_iff.1 (RadSew.radialDomain_subset_D hz)
    rw [OnePoint.coe_injective he,norm_cis] at h
    exact (lt_irrefl _ h)
  have htip : f (cpt (W s))≠pt (cis (W 0)) := by
    intro he
    change pt (radialTip W s)=pt (cis (W 0)) at he
    have he' := OnePoint.coe_injective he
    rw [←radialTip_at_zero (hg 0 zero_le)] at he'
    exact hs.ne' (hI ⟨zero_le,le_rfl⟩ ⟨le_rfl,zero_le⟩ he')
  filter_upwards [ae_chart_avoids_finite_access (extended_radialInv hW (hg s le_rfl)) hnot hfin hq hρ hx htip] with r hr
  exact fun t he=>hr t (congrArg pt he)

end IGBlueprint.Lib.N28_1LaunchFiber

#print axioms IGBlueprint.Lib.N28_1LaunchFiber.finite_access_of_simple
#print axioms IGBlueprint.Lib.N28_1LaunchFiber.ae_no_launch_through_simple
