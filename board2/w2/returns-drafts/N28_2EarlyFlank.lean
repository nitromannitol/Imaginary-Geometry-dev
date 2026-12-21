import IGBlueprint.Lib.N28_2ActualLocalArc

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Immediately after closure every encounter with the old circle
is on its early flank. The late flank is excluded by local lift
simplicity; the compact middle of the old circle is separated from
the closing point. The statement is uniform over every hit. -/
theorem early_flank_of_localArc {a : Passage} {u s : ℝ}
    (hus : u<s) (hI : Icc u s⊆a.I)
    (hc : ContinuousOn a.pos a.I) (he : a.pos u=a.pos s)
    (hi : InjOn a.pos (Ico u s)) (hArc : a.localArc s)
    (ε : ℝ) (hε : 0<ε) :
    ∃ δ>0, ∀ t∈Ioo s (s+δ),∀ v∈Icc u s,
      a.pos t=a.pos v → v<u+ε := by
  obtain ⟨d,hd,hJ,hcJ,hiJ,_⟩ := hArc
  let b := max u (s-d/2)
  have hbs : b<s := max_lt hus (by linarith)
  have hbJ : Icc b s⊆Icc (s-d) (s+d) := fun v hv =>
    ⟨(show s-d≤b by dsimp [b]; linarith [le_max_right u (s-d/2)]).trans hv.1,by linarith [hv.2]⟩
  let K := a.pos '' Icc (u+ε) b
  have hKc : IsCompact K := isCompact_Icc.image_of_continuousOn
    (hc.mono fun v hv => hI ⟨by linarith [hv.1],hv.2.trans hbs.le⟩)
  have hn : a.pos s∉K := by
    rintro ⟨v,hv,hvEq⟩
    have hEq : v=u := hi ⟨by linarith [hv.1],hv.2.trans_lt hbs⟩ ⟨le_rfl,hus⟩ (hvEq.trans he.symm)
    linarith [hv.1]
  have hsc : ContinuousWithinAt a.pos (Icc (s-d) (s+d)) s := hcJ s ⟨by linarith,by linarith⟩
  have hnear := hsc.eventually (hKc.isClosed.isOpen_compl.mem_nhds hn)
  obtain ⟨N,hN,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hnear
  obtain ⟨r,hr,hrN⟩ := Metric.mem_nhds_iff.1 hN
  let δ := min r d
  have hδ : 0<δ := lt_min hr hd
  refine ⟨δ,hδ,?_⟩
  intro t ht v hv htv
  have htJ : t∈Icc (s-d) (s+d) := ⟨by linarith [ht.1],by linarith [ht.2,min_le_right r d]⟩
  have htN : t∈N := hrN (by rw [mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [ht.1,ht.2,min_le_left r d])
  have htNot : a.pos t∉K := hsub ⟨htN,htJ⟩
  by_contra! hbad
  by_cases hb : v≤b
  · exact htNot ⟨v,⟨hbad,hb⟩,htv.symm⟩
  · have hEq : t=v := hiJ htJ (hbJ ⟨(le_of_not_ge hb),hv.2⟩) htv
    linarith [ht.1,hv.2]

end IGBlueprint.Lib.N28_2
