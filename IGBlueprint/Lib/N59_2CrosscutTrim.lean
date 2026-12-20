import IGBlueprint.Lib.N59_2SimpleJoin
import IGBlueprint.Lib.N15_1Simple

set_option autoImplicit false
noncomputable section
open Set Topology
namespace IGBlueprint.Lib.N59_2

/-- Three simple pieces with a disjoint initial and terminal piece can
be trimmed at the last initial contact and first subsequent terminal
contact, forming a simple crosscut within their union. -/
theorem crosscut_of_three_pieces {U : Set ℂ} (hU : U⊆H)
    {L C R : Curve} (hL : L.Simple) (hC : C.Simple) (hR : R.Simple)
    {x y : ℝ} (hx : L.start=realPt x) (hy : R.finish=realPt y)
    (hLC : L.finish=C.start) (hCR : C.finish=R.start)
    (hLR : Disjoint L.trace R.trace)
    (hLt : L.trace⊆pt '' U∪{realPt x}) (hCt : C.trace⊆pt '' U)
    (hRt : R.trace⊆pt '' U∪{realPt y}) :
    ∃ D : Curve,Crosscut half D ∧ D.start=realPt x ∧ D.finish=realPt y ∧ D.openTrace⊆pt '' U := by
  have hLc : IsCompact L.trace := isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run L)
  have hRc : IsCompact R.trace := isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run R)
  let S := Icc (0:ℝ) 1∩C.run ⁻¹' L.trace
  have hS : IsCompact S := isCompact_Icc.inter_right (hLc.isClosed.preimage (N17_2Window.continuous_run C))
  have hS0 : (0:ℝ)∈S := ⟨unitInterval.zero_mem,by change C.start∈L.trace; rw [←hLC]; exact ⟨1,unitInterval.one_mem,rfl⟩⟩
  obtain ⟨a,ha,hamax⟩ := hS.exists_isMaxOn ⟨0,hS0⟩ continuous_id.continuousOn
  have ha1 : a<1 := by
    refine lt_of_le_of_ne ha.1.2 ?_
    intro he
    have hh := ha.2
    rw [he] at hh
    change C.finish∈L.trace at hh
    exact disjoint_left.1 hLR hh (hCR.symm ▸ ⟨0,unitInterval.zero_mem,rfl⟩)
  let T := Icc a 1∩C.run ⁻¹' R.trace
  have hT : IsCompact T := isCompact_Icc.inter_right (hRc.isClosed.preimage (N17_2Window.continuous_run C))
  have hT1 : (1:ℝ)∈T := ⟨⟨ha1.le,le_rfl⟩,by change C.finish∈R.trace; rw [hCR]; exact ⟨0,unitInterval.zero_mem,rfl⟩⟩
  obtain ⟨b,hb,hbmin⟩ := hT.exists_isMinOn ⟨1,hT1⟩ continuous_id.continuousOn
  have hab : a<b := by
    refine lt_of_le_of_ne hb.1.1 ?_
    intro he
    exact disjoint_left.1 hLR ha.2 (he ▸ hb.2)
  obtain ⟨u,hu,huEq⟩ := ha.2
  obtain ⟨v,hv,hvEq⟩ := hb.2
  have hCpoint (t : ℝ) (ht : t∈Icc 0 1) : C.run t∈half := by
    obtain ⟨z,hz,he⟩ := hCt ⟨t,ht,rfl⟩
    exact ⟨z,hU hz,he⟩
  have hu0 : 0<u := by
    refine lt_of_le_of_ne hu.1 ?_
    intro he
    have hh := hCpoint a ha.1
    rw [←huEq,←he,show L.run 0=L.start from rfl,hx] at hh
    obtain ⟨z,hz,heq⟩ := hh
    have hz' : z=(x:ℂ) := OnePoint.coe_injective heq
    simpa [hz',H,QuantumZipper.H] using hz
  have hv1 : v<1 := by
    refine lt_of_le_of_ne hv.2 ?_
    intro he
    have hh := hCpoint b ⟨ha.1.1.trans hb.1.1,hb.1.2⟩
    rw [←hvEq,he,show R.run 1=R.finish from rfl,hy] at hh
    obtain ⟨z,hz,heq⟩ := hh
    have hz' : z=(y:ℂ) := OnePoint.coe_injective heq
    simpa [hz',H,QuantumZipper.H] using hz
  let L' := L.part 0 u
  let C' := C.part a b
  let R' := R.part v 1
  have hL' := N4_5B.simple_part hL le_rfl hu0 hu.2
  have hC' := N4_5B.simple_part hC ha.1.1 hab hb.1.2
  have hR' := N4_5B.simple_part hR hv.1 hv1 le_rfl
  have hL't := N15_1.trace_part L (u:=0) (v:=u) le_rfl hu0.le hu.2
  have hC't := N15_1.trace_part C ha.1.1 hab.le hb.1.2
  have hR't := N15_1.trace_part R hv.1 hv1.le le_rfl
  have hLsub : L'.trace⊆L.trace := by rw [hL't]; exact image_mono fun t ht => ⟨ht.1,ht.2.trans hu.2⟩
  have hCsub : C'.trace⊆C.trace := by rw [hC't]; exact image_mono fun t ht => ⟨ha.1.1.trans ht.1,ht.2.trans hb.1.2⟩
  have hRsub : R'.trace⊆R.trace := by rw [hR't]; exact image_mono fun t ht => ⟨hv.1.trans ht.1,ht.2⟩
  have hL'fin : L'.finish=C'.start := by rw [N1_1J.part_finish,N1_1J.part_start]; exact huEq
  have hC'fin : C'.finish=R'.start := by rw [N1_1J.part_finish,N1_1J.part_start]; exact hvEq.symm
  have hdLC : L'.trace∩C'.trace={L'.finish} := by
    refine subset_antisymm ?_ ?_
    · intro p hp
      obtain ⟨t,ht,rfl⟩ := hC't ▸ hp.2
      have htS : t∈S := ⟨⟨ha.1.1.trans ht.1,ht.2.trans hb.1.2⟩,hLsub hp.1⟩
      have htEq : t=a := le_antisymm (hamax htS) ht.1
      rw [htEq,N1_1J.part_finish,huEq]
      exact mem_singleton _
    · rintro _ rfl
      refine ⟨⟨1,unitInterval.one_mem,rfl⟩,?_⟩
      rw [hL'fin]
      exact ⟨0,unitInterval.zero_mem,rfl⟩
  have hdCR : C'.trace∩R'.trace={C'.finish} := by
    refine subset_antisymm ?_ ?_
    · intro p hp
      obtain ⟨t,ht,rfl⟩ := hC't ▸ hp.1
      have htT : t∈T := ⟨⟨ht.1,ht.2.trans hb.1.2⟩,hRsub hp.2⟩
      have htEq : t=b := le_antisymm ht.2 (hbmin htT)
      rw [htEq,N1_1J.part_finish]
      exact mem_singleton _
    · rintro _ rfl
      refine ⟨⟨1,unitInterval.one_mem,rfl⟩,?_⟩
      rw [hC'fin]
      exact ⟨0,unitInterval.zero_mem,rfl⟩
  have hJoin := simple_join_trace hL' hC' hL'fin hdLC
  have hjR : (Curve.join L' C').trace∩R'.trace={(Curve.join L' C').finish} := by
    rw [hJoin.2.2.2,hJoin.2.2.1,union_inter_distrib_right,hdCR]
    have h0 : L'.trace∩R'.trace=∅ := disjoint_iff_inter_eq_empty.1 (hLR.mono hLsub hRsub)
    rw [h0,empty_union]
  let D := Curve.join (Curve.join L' C') R'
  have hD := simple_join_trace hJoin.1 hR' (hJoin.2.2.1.trans hC'fin) hjR
  have hD0 : D.start=realPt x := by change (Curve.join (Curve.join L' C') R').start=_; rw [hD.2.1,hJoin.2.1,N1_1J.part_start]; exact hx
  have hD1 : D.finish=realPt y := by change (Curve.join (Curve.join L' C') R').finish=_; rw [hD.2.2.1,N1_1J.part_finish]; exact hy
  have hDi : D.openTrace⊆pt '' U := by
    rintro _ ⟨t,ht,rfl⟩
    have htD : D.run t∈D.trace := ⟨t,Ioo_subset_Icc_self ht,rfl⟩
    rw [show D.trace=(Curve.join L' C').trace∪R'.trace from hD.2.2.2,hJoin.2.2.2] at htD
    rcases htD with (h|h)|h
    · rcases hLt (hLsub h) with h|h
      · exact h
      · have he : D.run t=D.run 0 := (show D.run t=realPt x from h).trans hD0.symm
        exact (ht.1.ne' (hD.1 (Ioo_subset_Icc_self ht) unitInterval.zero_mem he)).elim
    · exact hCt (hCsub h)
    · rcases hRt (hRsub h) with h|h
      · exact h
      · have he : D.run t=D.run 1 := (show D.run t=realPt y from h).trans hD1.symm
        exact (ht.2.ne (hD.1 (Ioo_subset_Icc_self ht) unitInterval.one_mem he)).elim
  refine ⟨D,⟨hD.1,hDi.trans (image_mono hU),?_,?_⟩,hD0,hD1,hDi⟩
  · rw [hD0,N1_1.isOpen_half.frontier_eq]
    exact N4_5B.realPt_mem_frontier x
  · rw [hD1,N1_1.isOpen_half.frontier_eq]
    exact N4_5B.realPt_mem_frontier y

end IGBlueprint.Lib.N59_2
