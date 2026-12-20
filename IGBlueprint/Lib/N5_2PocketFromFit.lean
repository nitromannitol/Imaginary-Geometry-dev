import IGBlueprint.Lib.N5_3ChartAt
import IGBlueprint.Lib.N3_2Arc
import IGBlueprint.Lib.N5_2RayGeometry

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N5_3

/-- A normalized fit with both endpoints in directed order and with
its genuine bank on the specified shore is an actual pocket. This
works for a finite simple holder as well as a complete chord. -/
theorem pocket_of_fit {c : Curve} (hc : c.Simple) {s : Side} {x : ℝ} {f : SphereMap}
    (hf : FitAt c s x f) (hbase : bank f s⊆s.physicalRay)
    (horder : c.firstTime {f (pt 0)} < c.firstTime {f pole}) :
    ∃ p : Pocket,p.ofChord c ∧ p.side=s ∧ p.chart=f ∧ p.chart (realPt s.sign)=realPt x ∧
      p.first=c.firstTime {f (pt 0)} ∧ p.last=c.firstTime {f pole} := by
  let a := c.firstTime {f (pt 0)}
  let b := c.firstTime {f pole}
  have hentry : f (pt 0)∈c.trace := by simpa [realPt] using hf.entry
  obtain ⟨ha,hae⟩ := N17_2Step.firstTime_spec hentry
  obtain ⟨hb,hbe⟩ := N17_2Step.firstTime_spec hf.exit
  let V := f '' half
  let U : Window := ⟨pt ⁻¹' V,hf.ext.1.2.1.1.preimage OnePoint.continuous_coe⟩
  have hV : V⊆half := hf.inside.trans sdiff_subset
  have hU : onSphere U=V := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩; exact hy
    · intro hz
      obtain ⟨y,_,rfl⟩ := hV hz
      exact ⟨y,hz,rfl⟩
  have hstrip : StripChart f (onSphere U) (c.run a) (c.run b) := by
    rw [hU]
    exact ⟨⟨hf.ext,hae.symm,hbe.symm⟩,hf.inj⟩
  have hUin : points U⊆H\c.finiteTrace := by
    intro z hz
    have h := hf.inside hz
    obtain ⟨w,hw,he⟩ := h.1
    exact ⟨OnePoint.coe_injective he ▸ hw,h.2⟩
  have hUc : IsPreconnected (points U) := by
    have h : value '' V=points U := by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩
        obtain ⟨y,_,rfl⟩ := hV hw
        exact hw
      · intro hz; exact ⟨pt z,hz,rfl⟩
    rw [←h]
    exact hf.ext.1.2.1.2.isPreconnected.image _ (fun z hz=>(N4_5.continuousAt_value (fun he=>N17_2Comp.pole_not_mem_half (he ▸ hV hz))).continuousWithinAt)
  have hUclosed : closure (points U)∩(H\c.finiteTrace)⊆points U := by
    intro z hz
    have hh : pt z∈closure V := by
      rw [←hU]
      exact OnePoint.continuous_coe.continuousOn.image_closure (mem_image_of_mem _ hz.1)
    exact hf.rel_closed ⟨hh,⟨z,hz.2.1,rfl⟩,hz.2.2⟩
  have hcomp : IsComp (H\c.finiteTrace) (points U) := by
    obtain ⟨z,hz⟩ := hf.ext.1.2.1.2.nonempty
    obtain ⟨w,_,rfl⟩ := hV hz
    have hw : w∈points U := hz
    refine ⟨w,hUin hw,Subset.antisymm (hUc.subset_connectedComponentIn hw hUin) ?_⟩
    exact isPreconnected_connectedComponentIn.subset_of_closure_inter_subset U.isOpen
      ⟨w,mem_connectedComponentIn (hUin hw),hw⟩ (fun z hz=>hUclosed ⟨hz.1,connectedComponentIn_subset _ _ hz.2⟩)
  let y := alongRay s.opp
  have hy0 : y.start=pt 0 := ray_along_start _
  have hy1 : y.finish=pole := ray_along_finish _
  have hyS : y.Simple := by rw [show y=alongRay s.opp from rfl,ray_along_eq]; exact N4_5B.simple_ofRaw (ray_formula_injective _)
  have hyopen : y.openTrace=s.opp.physicalRay := ray_along_openTrace _
  have hyH : y.trace⊆closure half := by
    intro z hz
    rcases trace_open_or_endpoint y hz with hz|hz
    · rw [hyopen] at hz
      obtain ⟨r,_,rfl⟩ := hz
      exact N9_8.realPt_mem_closure_half r
    · rcases hz with h|h
      · rw [h,hy0]; exact N1_1.pt_mem_cl (by simp)
      · rw [h,hy1]; exact N4_5.pole_mem_closure_half
  have hyc : f '' y.trace⊆c.trace := by
    rintro _ ⟨z,hz,rfl⟩
    rcases trace_open_or_endpoint y hz with hz|hz
    · rw [hyopen] at hz
      obtain ⟨r,hr,rfl⟩ := hz
      exact hf.opposite _ hr
    · rcases hz with h|h
      · rw [h,hy0]; exact hentry
      · rw [h,hy1]; exact hf.exit
  obtain ⟨R,hRi,hR,R0,R1⟩ := (show Inside c f y from ⟨hyS,⟨hy0,hy1,hyH⟩,hyc⟩).path hf.ext.2 hf.inj
  let P := N4_5B.partP c a b
  have hPi := N4_5B.partP_inj hc ha.1 horder hb.2
  have hP : range P=(c.part a b).trace := by rw [N4_5B.part_eq,N4_7Dim.trace_ofRaw]
  have hPc : range P⊆range c.rep := by
    rw [hP,←N7_1C.trace_eq_range,N15_1.trace_part c ha.1 horder.le hb.2]
    exact image_mono (Icc_subset_Icc ha.1 hb.2)
  have htr : f '' y.trace=(c.part a b).trace := by
    rw [←hR,←hP]
    apply subarc_unique hRi hPi (N7_1C.injective_rep hc)
    · rw [hR,←N7_1C.trace_eq_range]; exact hyc
    · exact hPc
    · rw [R0]; change f (pt 0)=c.run (a+(b-a)*0); simpa using hae.symm
    · rw [R1]; change f pole=c.run (a+(b-a)*1); simpa using hbe.symm
  have hpartS := N4_5B.simple_part hc ha.1 horder hb.2
  have hbank : bank f s.opp=(c.part a b).openTrace := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      have hz' : z∈y.openTrace := hyopen.symm ▸ hz
      have h := trace_open_or_endpoint (c.part a b) (htr ▸ mem_image_of_mem f ((image_mono Ioo_subset_Icc_self hz' : _∈y.trace)))
      rcases h with h|h
      · exact h
      · rcases h with h|h
        · rw [N1_1J.part_start,hae] at h
          have he := hf.inj (hyH ((image_mono Ioo_subset_Icc_self hz' : _∈y.trace))) (N1_1.pt_mem_cl (by simp)) h
          obtain ⟨r,hr,he'⟩ := hz
          have hh : (r:ℂ)=0 := OnePoint.coe_injective (he'.trans he)
          have hr0 : r=0 := by exact_mod_cast hh
          cases s <;> simp_all [Side.opp,Side.ray,Side.sign]
        · rw [N1_1J.part_finish,hbe] at h
          have he := hf.inj (hyH ((image_mono Ioo_subset_Icc_self hz' : _∈y.trace))) N4_5.pole_mem_closure_half h
          obtain ⟨r,_,he'⟩ := hz
          exact (OnePoint.coe_ne_infty (r:ℂ) (he'.trans he)).elim
    · intro z hz
      have hmem : z∈(c.part a b).trace := image_mono Ioo_subset_Icc_self hz
      rw [←htr] at hmem
      obtain ⟨w,hw,he⟩ := hmem
      rcases trace_open_or_endpoint y hw with hw|hw
      · exact ⟨w,hyopen ▸ hw,he⟩
      · obtain ⟨r,hr,hrz⟩ := hz
        rcases hw with h|h
        · have he' : (c.part a b).run r=(c.part a b).run 0 := by
            rw [hrz,←he,h,hy0,show (c.part a b).run 0=(c.part a b).start from rfl,N1_1J.part_start,hae]
          exact (hr.1.ne' (hpartS (Ioo_subset_Icc_self hr) unitInterval.zero_mem he')).elim
        · have he' : (c.part a b).run r=(c.part a b).run 1 := by
            rw [hrz,←he,h,hy1,show (c.part a b).run 1=(c.part a b).finish from rfl,N1_1J.part_finish,hbe]
          exact (hr.2.ne (hpartS (Ioo_subset_Icc_self hr) unitInterval.one_mem he')).elim
  obtain ⟨arg,harg⟩ := N4_5.exists_calibrated hstrip (hU.symm ▸ hV) (s := s) (fun t ht=>by
    obtain ⟨r,_,he⟩ := hbase (mem_image_of_mem f ⟨t,ht,rfl⟩)
    exact ⟨r,he.symm⟩)
  let p : Pocket := ⟨s,a,b,U,f,arg⟩
  have hp : p.ofChord c := ⟨ha.1,horder,hb.2,hcomp,hstrip,hbase,
    disjoint_left.2 (by rintro z ⟨w,⟨t,ht,rfl⟩,rfl⟩; exact (hf.shore t ht).2),hbank,hpartS,harg⟩
  exact ⟨p,hp,rfl,rfl,hf.mark,rfl,rfl⟩

end IGBlueprint.Lib.N5_2
