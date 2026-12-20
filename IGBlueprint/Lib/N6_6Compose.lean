import IGBlueprint.Lib.N6_6Exchange

/-! The normalized chart of an incident pocket in a pasted chord is the composite chart. -/
set_option autoImplicit false
noncomputable section
open Set
namespace IGBlueprint.Lib.N6_6Compose
open N6_6Region

variable {C Y : Curve} {p q b : Pocket} {x : ℝ}

theorem base_off (hp : p.ofChord C) : Disjoint p.base half := by
  rw [disjoint_left]
  intro z hz h
  obtain ⟨t, -, rfl⟩ := hp.2.2.2.2.2.1 hz
  exact (N4_5B.realPt_mem_frontier t).2 h

theorem composite_base (hb : b.ofChord (p.branch Y)) (hs : b.side = p.side) :
    MapsTo p.chart b.base p.base := by
  intro z hz
  have hm := hb.2.2.2.2.2.1 hz
  rw [hs] at hm
  exact mem_image_of_mem _ hm

theorem chart_avoids (hp : p.ofChord C) (hy : Y.Simple) (hf : p.follows Y)
    (hl : Y.trace ∩ (onSphere p.dom ∪ p.base) ⊆ (Y.between p.entry p.exit).trace)
    {z : Sph} (hz : z ∈ closure half) (hn : z ∉ (p.branch Y).trace)
    (hm : p.chart z ∈ onSphere p.dom ∪ p.base) : p.chart z ∉ Y.trace := by
  obtain ⟨-, -, -, hin, he⟩ := N6_6Branch.branch_geometry hp hy hf
  intro h
  have hh := hl ⟨h,hm⟩
  rw [← he] at hh
  obtain ⟨u,hu,huz⟩ := hh
  exact hn (hp.2.2.2.2.1.2 (hin hu) hz huz ▸ hu)

theorem base_avoids (hp : p.ofChord C) (hy : Y.Simple) (hf : p.follows Y)
    (hl : Y.trace ∩ (onSphere p.dom ∪ p.base) ⊆ (Y.between p.entry p.exit).trace)
    (hb : b.ofChord (p.branch Y)) (hs : b.side = p.side) {z : Sph} (hz : z ∈ b.base) :
    p.chart z ∉ Y.trace := by
  have hc := closure_mono ((dom_in hb).trans sdiff_subset) (base_closure hb hz)
  exact chart_avoids hp hy hf hl hc (disjoint_left.1 hb.2.2.2.2.2.2.1 hz)
    (Or.inr (composite_base hb hs hz))

theorem map_branch (hp : p.ofChord C) (hy : Y.Simple) (hf : p.follows Y) :
    MapsTo p.chart (p.branch Y).trace Y.trace := by
  obtain ⟨-, -, -, -, he⟩ := N6_6Branch.branch_geometry hp hy hf
  rw [mapsTo_iff_image_subset, he, Curve.between, N4_5B.part_eq, N19_2.trace_ofRaw]
  rintro _ ⟨t,rfl⟩
  exact N9_8.run_mem_trace Y _

theorem composite_region (hp : N9_8.ispec C x p) (hy : Y.Simple) (hf : p.follows Y)
    (hl : Y.trace ∩ (onSphere p.dom ∪ p.base) ⊆ (Y.between p.entry p.exit).trace)
    (hb : N9_8.ispec (p.branch Y) p.side.sign b) (hq : N9_8.ispec Y x q)
    (hs : b.side = p.side) : p.chart '' onSphere b.dom = onSphere q.dom := by
  have hbsub : onSphere b.dom ⊆ half := (dom_in hb.1).trans sdiff_subset
  have hpmap : MapsTo p.chart half (onSphere p.dom) := hp.1.2.2.2.2.1.1.1.1.2.2.1.mapsTo
  have hn : pole ∉ onSphere p.dom := by rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz
  have he := N17_2Comp.stripChart_comp hn hp.1.2.2.2.2.1 hb.1.2.2.2.2.1 hbsub
  have hD : p.chart '' onSphere b.dom ⊆ half \ Y.trace := by
    rintro _ ⟨z,hz,rfl⟩
    have hzp := hpmap (hbsub hz)
    exact ⟨(dom_in hp.1 hzp).1, chart_avoids hp.1 hy hf hl (subset_closure (hbsub hz))
      (dom_in hb.1 hz).2 (Or.inl hzp)⟩
  refine region_at he.1.1.1.2.1 (dom_region hq.1) hD (dom_in hq.1) ?_ (dom_closed hq.1)
    (N6_6.not_mem_trace hq) ?_ (base_closure hq.1 hq.2.1)
  · have hct := hp.1.2.2.2.2.1.1.1.2.mono (closure_mono hbsub)
    have hcl : closure (p.chart '' onSphere b.dom) ⊆ p.chart '' closure (onSphere b.dom) :=
      closure_minimal (image_mono subset_closure)
        (isClosed_closure.isCompact.image_of_continuousOn hct).isClosed
    rintro z ⟨hzc,hzh,hzy⟩
    obtain ⟨u,hu,rfl⟩ := hcl hzc
    rcases closed_cases hb.1 hu with h | h | ⟨t,-,rfl⟩
    · exact mem_image_of_mem _ h
    · exact (disjoint_left.1 (base_off hp.1) (composite_base hb.1 hs h) hzh).elim
    · exact (hzy (map_branch hp.1 hy hf (N9_8.run_mem_trace _ t))).elim
  · have hct := hp.1.2.2.2.2.1.1.1.2.mono (closure_mono hbsub)
    rw [← hp.2.2.1]
    exact hct.image_closure (mem_image_of_mem _ (base_closure hb.1 hb.2.1))

theorem opp_mem (hp : p.ofChord C) {t : ℝ} (ht : p.side.sign * t < 0) :
    p.chart (realPt t) ∈ C.trace := by
  have h : realPt t ∈ p.side.opp.physicalRay :=
    N9_8.mem_physicalRay.2 (by rw [N6_6.opp_sign]; linarith)
  have hh : p.chart (realPt t) ∈ bank p.chart p.side.opp := mem_image_of_mem _ h
  rw [hp.2.2.2.2.2.2.2.1] at hh
  exact N9_8.openTrace_part_subset C _ _ hh

theorem composite_chart (hp : N9_8.ispec C x p) (hy : Y.Simple) (hf : p.follows Y)
    (hl : Y.trace ∩ (onSphere p.dom ∪ p.base) ⊆ (Y.between p.entry p.exit).trace)
    (hb : N9_8.ispec (p.branch Y) p.side.sign b) (hq : N9_8.ispec Y x q) :
    EqOn q.chart (p.chart ∘ b.chart) (closure half) := by
  have hs : b.side = p.side := N6_6.side_eq_of_sign (N6_6.ispec_sign hb)
    (by rw [N6_6.sign_mul_self]; exact one_pos)
  have hsq := N6_6.side_eq_of_sign (N6_6.ispec_sign hq) (N6_6.ispec_sign hp)
  have hn : pole ∉ onSphere p.dom := by rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz
  have he := N17_2Comp.stripChart_comp hn hp.1.2.2.2.2.1 hb.1.2.2.2.2.1
    ((dom_in hb.1).trans sdiff_subset)
  rw [composite_region hp hy hf hl hb hq hs] at he
  have hqc := hq.1.2.2.2.2.1
  refine EqOn.symm (N6_6.eqOn_of_signs (σ := p.side.sign) (T := Y.trace)
    (N6_6.sign_mul_self _) he.1.1 hqc.1.1 hqc.2
    (fun u hu => by obtain ⟨z, -, rfl⟩ := hu; exact OnePoint.coe_ne_infty z)
    ?_ ?_ ?_ ?_ ?_ ?_)
  · intro t ht
    exact base_avoids hp.1 hy hf hl hb.1 hs
      ⟨realPt t, N9_8.mem_physicalRay.2 (by rwa [hs]), rfl⟩
  · intro t ht
    exact map_branch hp.1 hy hf (opp_mem hb.1 (by rwa [hs]))
  · intro t ht
    exact disjoint_left.1 hq.1.2.2.2.2.2.2.1
      ⟨realPt t, N9_8.mem_physicalRay.2 (by rwa [hsq]), rfl⟩
  · intro t ht
    exact opp_mem hq.1 (by rwa [hsq])
  · rw [hqc.1.2.1]
    exact N9_8.run_mem_trace Y _
  · rw [Function.comp_apply, ← hs, hb.2.2.1, hp.2.2.1, hs, ← hsq, hq.2.2.1]

theorem witnesses {w : Word} (hw : w.ordered) (hc : Holder C .right w)
    (h : Pasted C Y .right) (hy : Holder Y .right w)
    (m : ℝ × ℝ) (hm : m ∈ w.right) (hm0 : m.1 ≠ 0) :
    N6_6.Witnesses (changeEnds C) (changeEnds Y) (-(m.1)⁻¹) := by
  obtain ⟨p,hp⟩ := N6_6Pocket.exists_ispec_mark hc hm hm0
  obtain ⟨q,hq⟩ := N6_6Pocket.exists_ispec_mark hy hm hm0
  obtain ⟨hf,hl⟩ := N6_6Exchange.follows_mark hw hc h hm hm0 hp
  have hs := N6_6Pocket.simple_changeEnds hy.1
  obtain ⟨b,hb⟩ := N6_6Branch.branch_incident hp hs hf (N6_6.not_mem_trace hq)
  exact ⟨p,b,q,hp,hb,hq,composite_chart hp hs hf hl hb hq⟩

end IGBlueprint.Lib.N6_6Compose
