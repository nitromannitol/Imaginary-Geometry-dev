import IGBlueprint.Lib.N3_2PocketTransitionAnchor
import IGBlueprint.Lib.N15_1Gaps
import IGBlueprint.Lib.N19_2Geo
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N3_2
open IGBlueprint

/-- The inverse time map on the trace of a compact simple chord is
continuous, including at its two endpoints. -/
theorem continuousOn_chord_time {c : Curve} (hc : c.Simple) :
    ContinuousOn (Function.invFunOn c.run unitInterval) (c.run '' unitInterval) := by
  let g := Function.invFunOn c.run unitInterval
  have hleft := hc.leftInvOn_invFunOn
  rw [continuousOn_iff_isClosed]
  intro T hT
  refine ⟨c.run '' (unitInterval∩T), ((isCompact_Icc.inter_right hT).image_of_continuousOn
    ((N1_2.continuousOn_run c).mono inter_subset_left)).isClosed,?_⟩
  ext z
  simp only [mem_inter_iff,mem_preimage]
  constructor
  · rintro ⟨hz,⟨u,hu,rfl⟩⟩
    exact ⟨u,⟨hu,hleft hu ▸ hz⟩,rfl⟩
  · rintro ⟨u,⟨hu,hT⟩,rfl⟩
    exact ⟨by rwa [hleft hu],mem_image_of_mem c.run hu⟩

/-- On the curve bank, positive radius from the pocket entry is
ordered exactly as the original curve time. This applies to both
orientations and to contacts with the real boundary. -/
theorem pocket_curve_bank_order {c : Curve} (hc : c.Simple) {p : Pocket} (hp : p.ofChord c) :
    StrictMonoOn (fun r : ℝ=>Function.invFunOn c.run unitInterval
      (p.chart (realPt (p.side.opp.sign*r)))) (Ici 0) := by
  let F := fun r : ℝ=>p.chart (realPt (p.side.opp.sign*r))
  let g := Function.invFunOn c.run unitInterval
  have hmap (r : ℝ) (hr : 0<r) : F r∈c.run '' Ioo p.first p.last := by
    rw [←N15_1.openTrace_part' hc hp.1 hp.2.1 hp.2.2.1,←show p.arc c=c.part p.first p.last from rfl,
      ←hp.2.2.2.2.2.2.2.1]
    refine ⟨realPt (p.side.opp.sign*r),⟨_,?_ ,rfl⟩,rfl⟩
    cases h : p.side <;> simp [Side.opp,Side.ray,Side.sign,h,hr]
  have hz : F 0=c.run p.first := by simpa [F,realPt] using hp.2.2.2.2.1.1.2.1
  have hfirst : p.first∈unitInterval := ⟨hp.1,hp.2.1.le.trans hp.2.2.1⟩
  have hRange : MapsTo F (Ici 0) (c.run '' unitInterval) := by
    intro r hr
    rcases hr.eq_or_lt with rfl|hr
    · rw [hz]; exact mem_image_of_mem _ hfirst
    · exact image_mono (fun u hu=>show u∈unitInterval from
        ⟨hp.1.trans hu.1.le,hu.2.le.trans hp.2.2.1⟩) (hmap r hr)
  have hFc : ContinuousOn F (Ici 0) :=
    hp.2.2.2.2.1.1.1.2.comp
      ((N19_2.continuous_realPt.comp (continuous_const.mul continuous_id)).continuousOn)
      (fun _ _=>N9_8.realPt_mem_closure_half _)
  have hgF := (continuousOn_chord_time hc).comp hFc hRange
  have hI : InjOn (g∘F) (Ici 0) := by
    intro a ha b hb he
    obtain ⟨u,hu,huF⟩ := hRange ha
    obtain ⟨v,hv,hvF⟩ := hRange hb
    change g (F a)=g (F b) at he
    rw [←huF,←hvF,hc.leftInvOn_invFunOn hu,hc.leftInvOn_invFunOn hv] at he
    have h : F a=F b := huF.symm.trans (he ▸ hvF)
    have hpt := hp.2.2.2.2.1.2 (N9_8.realPt_mem_closure_half _) (N9_8.realPt_mem_closure_half _) h
    have hre := congrArg (fun x : Sph=>(value x).re) hpt
    change p.side.opp.sign*a=p.side.opp.sign*b at hre
    cases p.side <;> simp [Side.opp,Side.sign] at hre <;> exact hre
  intro a ha b hb hab
  have hb' : 0<b := lt_of_le_of_lt ha hab
  obtain ⟨u,hu,he⟩ := hmap b hb'
  have hends : (g∘F) 0≤(g∘F) b := by
    simp only [Function.comp_apply,hz,←he,hc.leftInvOn_invFunOn hfirst,
      hc.leftInvOn_invFunOn (show u∈unitInterval from ⟨hp.1.trans hu.1.le,hu.2.le.trans hp.2.2.1⟩)]
    exact hu.1.le
  exact (ContinuousOn.strictMonoOn_of_injOn_Icc hb hends
    (hgF.mono Icc_subset_Ici_self) (hI.mono Icc_subset_Ici_self)) ⟨ha,hab.le⟩ ⟨hb,le_rfl⟩ hab

end IGBlueprint.Lib.N3_2
