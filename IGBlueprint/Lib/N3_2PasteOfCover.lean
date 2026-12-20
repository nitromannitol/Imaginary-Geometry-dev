import IGBlueprint.Lib.N3_2ContactClosed
import IGBlueprint.Lib.N15_1Cover

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N3_2
open IGBlueprint N5_3 N6_6Region

/-- Topological pasting from the closed-side cover and genuine contact
inclusion. Both curves may touch the holder and their real boundaries. -/
theorem pasted_of_side_cover {s : Side} {c y : Curve}
    (hc : c.Simple ∧ halfChord c) (hy : y.Simple ∧ halfChord y) (hm : SideThin s y)
    (hContact : shoreContactTrace s c⊆y.trace)
    (hCover : y.trace⊆shoreContactTrace s c ∪ ⋃ p : Pocket,⋃ (_ : p.ofChord c ∧ p.side=s),closure (onSphere p.dom)) :
    Pasted c y s := by
  let T := fun t : ℝ=>y.firstTime {c.run t}
  have hT (t : ℝ) (ht : t∈sideContacts s c) : T t∈unitInterval ∧ y.run (T t)=c.run t :=
    N17_2Step.firstTime_spec (hContact ⟨N9_8.run_mem_trace c t,ht.2⟩)
  have hTs : StrictMonoOn T (sideContacts s c) := by
    intro t ht u hu htu
    have hheight := side_contact_order hc ht hu htu
    have ht' : T t∈sideContacts s y := ⟨(hT t ht).1,by change y.run (T t)∈sideShore s; rw [(hT t ht).2]; exact ht.2⟩
    have hu' : T u∈sideContacts s y := ⟨(hT u hu).1,by change y.run (T u)∈sideShore s; rw [(hT u hu).2]; exact hu.2⟩
    by_contra hn
    have h := (side_contact_order hy).monotoneOn hu' ht' (le_of_not_gt hn)
    change heightOf (y.run (T u))≤heightOf (y.run (T t)) at h
    rw [(hT u hu).2,(hT t ht).2] at h
    exact hheight.not_ge h
  have hPre {p : Pocket} (hp : p.ofChord c) (hs : p.side=s) : y.precedes p.entry p.exit := by
    obtain ⟨hf,hl⟩ := side_contacts hp hs
    have e₁ : p.entry=c.run p.first := hp.2.2.2.2.1.1.2.1
    have e₂ : p.exit=c.run p.last := hp.2.2.2.2.1.1.2.2
    rw [e₁,e₂]
    exact ⟨hContact ⟨N9_8.run_mem_trace c _,hf.2⟩,hContact ⟨N9_8.run_mem_trace c _,hl.2⟩,
      (hTs hf hl hp.2.1).le⟩
  have hFollows {p : Pocket} (hp : p.ofChord c) (hs : p.side=s) : p.follows y := by
    refine ⟨hPre hp hs,?_⟩
    obtain ⟨hf,hl⟩ := side_contacts hp hs
    let a := T p.first
    let b := T p.last
    have ha : a∈unitInterval := (hT _ hf).1
    have hb : b∈unitInterval := (hT _ hl).1
    have hab : a<b := hTs hf hl hp.2.1
    let A := y.run '' Ioo a b
    have hAc : IsPreconnected A := (convex_Ioo a b).isPreconnected.image y.run (N17_2Window.continuous_run y).continuousOn
    have hn : Disjoint A (shoreContactTrace s c) := by
      refine disjoint_left.2 ?_
      rintro z ⟨u,hu,rfl⟩ ⟨hc',hz⟩
      obtain ⟨v,hv,he⟩ := hc'
      have hv' : v∈sideContacts s c := ⟨hv,by change c.run v∈sideShore s; rw [he]; exact hz⟩
      have hu' : u∈unitInterval := ⟨ha.1.trans hu.1.le,hu.2.le.trans hb.2⟩
      have heT : T v=u := hy.1 (hT v hv').1 hu' ((hT v hv').2.trans he)
      have hvGap : v∈Ioo p.first p.last := by
        refine ⟨?_,?_⟩
        · by_contra hn
          exact hu.1.not_ge (heT ▸ hTs.monotoneOn hv' hf (le_of_not_gt hn))
        · by_contra hn
          exact hu.2.not_ge (heT ▸ hTs.monotoneOn hl hv' (le_of_not_gt hn))
      exact disjoint_left.1 (gap_side hc hp hs) hvGap hv'
    have hAcover : A⊆shoreContactTrace s c ∪ ⋃ p : Pocket,⋃ (_ : p.ofChord c ∧ p.side=s),closure (onSphere p.dom) := by
      rintro _ ⟨t,_,rfl⟩
      exact hCover (N9_8.run_mem_trace y t)
    obtain ⟨m,hm⟩ := exists_between hab
    have hmA : y.run m∈A := ⟨m,hm,rfl⟩
    obtain h|h := hAcover hmA
    · exact (disjoint_left.1 hn hmA h).elim
    obtain ⟨q,hq⟩ := mem_iUnion.1 h
    obtain ⟨⟨hq,ht⟩,hmq⟩ := mem_iUnion.1 hq
    have hqA := connected_in_one_pocket hc hAc hn hAcover hq ht ⟨y.run m,hmA,hmq⟩
    have hcl : y.run '' Icc a b⊆closure (onSphere q.dom) := by
      rintro _ ⟨t,ht,rfl⟩
      have ht' : t∈closure (Ioo a b) := by rwa [closure_Ioo hab.ne]
      exact closure_minimal hqA isClosed_closure (mem_closure_image (N17_2Window.continuous_run y).continuousAt ht')
    have hpa : c.run p.first∈closure (onSphere q.dom) := (hT _ hf).2 ▸ hcl ⟨a,left_mem_Icc.2 hab.le,rfl⟩
    have hpb : c.run p.last∈closure (onSphere q.dom) := (hT _ hl).2 ▸ hcl ⟨b,right_mem_Icc.2 hab.le,rfl⟩
    have hpa' := (run_mem hq hc.1 hf.1).1 hpa
    have hpb' := (run_mem hq hc.1 hl.1).1 hpb
    obtain ⟨v,hv⟩ := exists_between hp.2.1
    have hd := N5_3.dom_of_overlap hc hp hs hq ht hv ⟨hpa'.1.trans_lt hv.1,hv.2.trans_le hpb'.2⟩
    intro z hz
    obtain ⟨t,ht,he⟩ := (N15_1.trace_between_iff (hPre hp hs) z).1 hz
    have e₁ : p.entry=c.run p.first := hp.2.2.2.2.1.1.2.1
    have e₂ : p.exit=c.run p.last := hp.2.2.2.2.1.1.2.2
    rw [e₁,e₂] at ht
    rw [←he,hd]
    exact hcl ⟨t,ht,rfl⟩
  refine ⟨hy.2,hy.1,?_,fun p hp hs=>hFollows hp hs,?_,?_⟩
  · intro z hz
    exact hContact ⟨hz.1,subset_closure hz.2⟩
  · intro p q hp hs hq ht h
    obtain ⟨_,hpL⟩ := side_contacts hp hs
    obtain ⟨hqF,_⟩ := side_contacts hq ht
    have e₁ : p.exit=c.run p.last := hp.2.2.2.2.1.1.2.2
    have e₂ : q.entry=c.run q.first := hq.2.2.2.2.1.1.2.1
    rw [e₁,e₂]
    exact ⟨hContact ⟨N9_8.run_mem_trace c _,hpL.2⟩,hContact ⟨N9_8.run_mem_trace c _,hqF.2⟩,hTs.monotoneOn hpL hqF h⟩
  · let B := unitInterval ∩ y.run ⁻¹' shoreContactTrace s c
    have hBc : IsCompact B := isCompact_Icc.inter_right ((isClosed_shoreContactTrace s c).preimage (N17_2Window.continuous_run y))
    have h0 : (0:ℝ)∈B := by
      exact ⟨by norm_num,by change y.run 0∈shoreContactTrace s c; change y.start∈shoreContactTrace s c; rw [hy.2.1,←hc.2.1]; exact ⟨N9_8.run_mem_trace c 0,(side_end_contacts (side:=s) hc.2).1.2⟩⟩
    have h1 : (1:ℝ)∈B := by
      exact ⟨by norm_num,by change y.run 1∈shoreContactTrace s c; change y.finish∈shoreContactTrace s c; rw [hy.2.2.1,←hc.2.2.1]; exact ⟨N9_8.run_mem_trace c 1,(side_end_contacts (side:=s) hc.2).2.2⟩⟩
    let U := ⋃ p : Pocket,⋃ (_ : p.ofChord c ∧ p.side=s),(y.between p.entry p.exit).trace
    have hOutside (t : ℝ) (ht : t∈unitInterval) (hn : t∉B) : y.run t∈U := by
      obtain ⟨a,⟨ha,hat⟩,hma⟩ := (hBc.inter_right (isClosed_Iic (a:=t))).exists_isMaxOn ⟨0,h0,ht.1⟩ continuous_id.continuousOn
      obtain ⟨b,⟨hb,hbt⟩,hmb⟩ := (hBc.inter_right (isClosed_Ici (a:=t))).exists_isMinOn ⟨1,h1,ht.2⟩ continuous_id.continuousOn
      have hgap : t∈Ioo a b := ⟨lt_of_le_of_ne hat (fun h=>hn (h ▸ ha)),lt_of_le_of_ne hbt (fun h=>hn (h.symm ▸ hb))⟩
      have hdis : Disjoint (Ioo a b) B := by
        refine disjoint_left.2 fun u hu huc=>?_
        rcases le_total u t with h|h
        · exact hu.1.not_ge (hma ⟨huc,h⟩)
        · exact hu.2.not_ge (hmb ⟨huc,h⟩)
      obtain ⟨u,hu,heu⟩ := ha.2.1
      obtain ⟨v,hv,hev⟩ := hb.2.1
      have hu' : u∈sideContacts s c := ⟨hu,by change c.run u∈sideShore s; rw [heu]; exact ha.2.2⟩
      have hv' : v∈sideContacts s c := ⟨hv,by change c.run v∈sideShore s; rw [hev]; exact hb.2.2⟩
      have hTa : T u=a := hy.1 (hT u hu').1 ha.1 ((hT u hu').2.trans heu)
      have hTb : T v=b := hy.1 (hT v hv').1 hb.1 ((hT v hv').2.trans hev)
      have huv : u<v := by
        by_contra hn
        have h := hTs.monotoneOn hv' hu' (le_of_not_gt hn)
        rw [hTa,hTb] at h
        exact (hgap.1.trans hgap.2).not_ge h
      have hno : Disjoint (Ioo u v) (sideContacts s c) := by
        refine disjoint_left.2 fun m hm hm' => ?_
        have hTm : T m∈Ioo a b := ⟨hTa ▸ hTs hu' hm' hm.1,hTb ▸ hTs hm' hv' hm.2⟩
        exact disjoint_left.1 hdis hTm ⟨(hT _ hm').1,by change y.run (T m)∈shoreContactTrace s c; rw [(hT _ hm').2]; exact ⟨N9_8.run_mem_trace c m,hm'.2⟩⟩
      obtain ⟨p,hp,hs,hpf,hpl⟩ := N5_3.between_contacts hc hu' hv' huv hno
      have e₁ : p.entry=c.run u := hp.2.2.2.2.1.1.2.1.trans (congrArg c.run hpf)
      have e₂ : p.exit=c.run v := hp.2.2.2.2.1.1.2.2.trans (congrArg c.run hpl)
      refine mem_iUnion.2 ⟨p,mem_iUnion.2 ⟨⟨hp,hs⟩,(N15_1.trace_between_iff (hPre hp hs) _).2 ?_⟩⟩
      refine ⟨t,?_,rfl⟩
      rw [e₁,e₂]
      change t∈Icc (T u) (T v)
      rw [hTa,hTb]
      exact Ioo_subset_Icc_self hgap
    have hd := N5_3.gaps_dense hy hm
    rintro z ⟨t,ht,rfl⟩
    have hsub : y.run '' (unitInterval \ sideContacts s y)⊆U := by
      rintro _ ⟨u,hu,rfl⟩
      exact hOutside u hu.1 (fun h=>hu.2 ⟨h.1,h.2.2⟩)
    exact closure_mono hsub (mem_closure_image (N17_2Window.continuous_run y).continuousAt (hd ht))

end IGBlueprint.Lib.N3_2
