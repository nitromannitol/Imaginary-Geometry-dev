import IGBlueprint.Lib.N5_3CommonOrder
import IGBlueprint.Lib.N5_3PairCellKinds

set_option autoImplicit false
noncomputable section
open Set Topology
namespace IGBlueprint.Lib.N5_3
open IGBlueprint N3_2 N6_6Region

/-- The entire normalized holder bank maps onto the corresponding directed
arc of the original holder. -/
theorem chart_bank_clock {c : Curve} (hc : c.Simple) {p : Pocket} (hp : p.ofChord c)
    {z : Sph} (hz : z ∈ sideShore p.side.opp) :
    ∃ t ∈ Icc p.first p.last, p.chart z = c.run t := by
  rcases shore_cases hz with rfl | ⟨x,hx,rfl⟩
  · exact ⟨p.last,right_mem_Icc.2 hp.2.1.le,hp.2.2.2.2.1.1.2.2⟩
  by_cases he : x = 0
  · subst x
    exact ⟨p.first,left_mem_Icc.2 hp.2.1.le,hp.2.2.2.2.1.1.2.1⟩
  have hx' : x ∈ p.side.opp.ray := hx.lt_of_ne (fun h => he (mul_eq_zero.1 h.symm |>.resolve_left (by cases p.side <;> norm_num [Side.opp,Side.sign])))
  have hmem : p.chart (realPt x) ∈ (p.arc c).openTrace := by
    rw [←hp.2.2.2.2.2.2.2.1]
    exact mem_image_of_mem _ (N9_8.mem_physicalRay.2 hx')
  rw [Pocket.arc,N4_5B.openTrace_part hc hp.1 hp.2.1 hp.2.2.1] at hmem
  obtain ⟨u,hu,he⟩ := hmem
  exact ⟨p.first+(p.last-p.first)*u,⟨by nlinarith [hp.2.1,hu.1],
    by nlinarith [hp.2.1,hu.2]⟩,he.symm⟩

/-- At any point of the closed selected holder disk, the pasted neighbor
can only visit within the branch of that very disk. -/
theorem pasted_local_closed {c y : Curve} {side : Side} (hc : c.Simple ∧ halfChord c)
    (hm : SideThin side c) (hy : Pasted c y side) {p : Pocket} (hp : p.ofChord c)
    (hs : p.side = side) :
    y.trace ∩ closure (onSphere p.dom) ⊆ (y.between p.entry p.exit).trace := by
  rintro z ⟨hz,hcl⟩
  rcases closed_cases hp hcl with h | h | ⟨t,ht,rfl⟩
  · exact pasted_local hp hc.1 hy ⟨hz,Or.inl h⟩
  · exact pasted_local hp hc.1 hy ⟨hz,Or.inr h⟩
  rcases ht.1.eq_or_lt with he | hlt
  · subst t
    rw [←hp.2.2.2.2.1.1.2.1]
    have hpre := (hy.2.2.2.1 p hp hs).1
    obtain ⟨hA,hAe⟩ := N17_2Step.firstTime_spec hpre.1
    obtain ⟨hB,hBe⟩ := N17_2Step.firstTime_spec hpre.2.1
    rw [Curve.between,N15_1.trace_part y hA.1 hpre.2.2 hB.2]
    exact ⟨_,left_mem_Icc.2 hpre.2.2,hAe⟩
  rcases ht.2.eq_or_lt with he | hlt'
  · subst t
    rw [←hp.2.2.2.2.1.1.2.2]
    have hpre := (hy.2.2.2.1 p hp hs).1
    obtain ⟨hA,hAe⟩ := N17_2Step.firstTime_spec hpre.1
    obtain ⟨hB,hBe⟩ := N17_2Step.firstTime_spec hpre.2.1
    rw [Curve.between,N15_1.trace_part y hA.1 hpre.2.2 hB.2]
    exact ⟨_,right_mem_Icc.2 hpre.2.2,hBe⟩
  let Y := sideReadPieces (side := side) (c := c) y
  have hY := sideReadPieces_good hy
  have hPaste : pastedPath hc hY = y := paste_read_eq hc hm hy
  rw [←hPaste,pasted_trace] at hz
  obtain ⟨u,hu,he⟩ := hz
  have ht' := Icc_subset_Icc hp.1 hp.2.2.1 ht
  rcases common_paste_interval hc hY hu ht' he with ⟨he',huc⟩ | ⟨q,hq,hqs,hqu,hqt⟩
  · exact (disjoint_left.1 (gap_side hc hp hs) ⟨hlt,hlt'⟩ (he' ▸ huc)).elim
  · have hd := dom_of_overlap hc hq hqs hp hs hqt ⟨hlt,hlt'⟩
    obtain ⟨hf,hl⟩ := times_of_dom hc hq hp hd
    have hpu : u ∈ Ioo p.first p.last := by rwa [←hf,←hl]
    rw [paste_open hc hp hs hpu] at he
    have hsub := N3_2.time_bij hp
    have hs' : (Y (sideDiskOf hp hs)).run (localTime p u) ∈ (Y (sideDiskOf hp hs)).trace :=
      N9_8.run_mem_trace _ _
    rw [he] at hs'
    let i := sideDiskOf hp hs
    obtain ⟨hr,hrs,hrd⟩ := side_rep_info i
    obtain ⟨hentry,hexit⟩ := same_ends hr hp hc.1 (congrArg onSphere hrd)
    change c.run t ∈ (((sideRepresentative i).branch y).map (sideRepresentative i).chart).trace at hs'
    rwa [pasted_chart_trace hy hr hrs,hentry,hexit] at hs'

/-- A physical point of the normalized holder disk belongs to the pasted
neighbor exactly when its preimage belongs to that disk's branch. -/
theorem chart_branch_mem_iff {c y : Curve} {side : Side}
    (hc : c.Simple ∧ halfChord c) (hm : SideThin side c) (hy : Pasted c y side)
    {p : Pocket} (hp : p.ofChord c) (hs : p.side = side) {z : Sph} (hz : z ∈ closure half) :
    p.chart z ∈ y.trace ↔ z ∈ (p.branch y).trace := by
  constructor
  · intro h
    have hcl : p.chart z ∈ closure (onSphere p.dom) := by
      rw [←N6_6Branch.closed_image hp]
      exact mem_image_of_mem _ hz
    have hseg := pasted_local_closed hc hm hy hp hs ⟨h,hcl⟩
    obtain ⟨_,_,_,ht,he⟩ := N6_6Branch.branch_geometry hp hy.2.1 (hy.2.2.2.1 p hp hs)
    rw [←he] at hseg
    obtain ⟨w,hw,he'⟩ := hseg
    exact hp.2.2.2.2.1.2 (ht hw) hz he' ▸ hw
  · intro h; exact N6_6Compose.map_branch hp hy.2.1 (hy.2.2.2.1 p hp hs) h

/-- A common point in the closure of a holder disk has preimage on the
normalized holder bank, including its endpoints. -/
theorem chart_holder_bank {c : Curve} {p : Pocket} (hp : p.ofChord c)
    {z : Sph} (hz : z ∈ closure half) (hc : p.chart z ∈ c.trace) :
    z ∈ sideShore p.side.opp := by
  by_cases hh : z ∈ half
  · exact ((dom_in hp (hp.2.2.2.2.1.1.1.1.2.2.1.mapsTo hh)).2 hc).elim
  by_cases hpol : z = pole
  · exact hpol.symm ▸ N14_1.pole_mem_closure_ray _
  obtain ⟨x,rfl⟩ := N4_5B.frontier_real ⟨hz,hh⟩ hpol
  by_cases hx0 : x = 0
  · exact hx0.symm ▸ N14_1.zero_mem_closure_ray _
  rcases N4_5H.ray_cases p.side hx0 with h | h
  · exact (disjoint_left.1 hp.2.2.2.2.2.2.1 ⟨_,N9_8.mem_physicalRay.2 h,rfl⟩ hc).elim
  · exact subset_closure (N9_8.mem_physicalRay.2 h)

/-- The boundary of a genuine intervening gap meets both paths exactly at
the two distinguished physical endpoints. -/
theorem gap_common_ends {c y : Curve} {side : Side} (hc : c.Simple ∧ halfChord c)
    (hm : SideThin side c) (hy : Pasted c y side)
    {p q : Pocket} (hp : p.ofChord c) (hs : p.side = side) (hq : q.ofChord (p.branch y))
    (hgap : q.side = p.side.opp) :
    closure (p.chart '' onSphere q.dom) ∩ (c.trace ∩ y.trace) =
      {p.chart q.entry,p.chart q.exit} := by
  have hbranch := N6_6Branch.branch_geometry hp hy.2.1 (hy.2.2.2.1 p hp hs)
  have hBc : (p.branch y).Simple ∧ halfChord (p.branch y) := ⟨hbranch.1,hbranch.2.1,hbranch.2.2.1,hbranch.2.2.2.1⟩
  have hsub := (dom_in hq).trans sdiff_subset
  have hct := hp.2.2.2.2.1.1.1.2.mono (closure_mono hsub)
  have hcl : closure (p.chart '' onSphere q.dom) ⊆ p.chart '' closure (onSphere q.dom) :=
    closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn hct).isClosed
  have hcl' : p.chart '' closure (onSphere q.dom) ⊆ closure (p.chart '' onSphere q.dom) :=
    hct.image_closure
  ext z
  constructor
  · rintro ⟨hz,hzc,hzy⟩
    obtain ⟨u,hu,rfl⟩ := hcl hz
    have hu' := closure_mono hsub hu
    rcases closed_cases hq hu with hi | hb | ⟨t,ht,rfl⟩
    · exact ((subdivided_cell hc.1 hy hp hs hq).2.1 (mem_image_of_mem _ hi)).2 (Or.inl hzc) |>.elim
    · exact (disjoint_left.1 hq.2.2.2.2.2.2.1 hb ((chart_branch_mem_iff hc hm hy hp hs hu').1 hzy)).elim
    · have hbank := chart_holder_bank hp hu' hzc
      have htc : t ∈ sideContacts q.side (p.branch y) :=
        ⟨Icc_subset_Icc hq.1 hq.2.2.1 ht,by rwa [hgap]⟩
      have ht' : t ∉ Ioo q.first q.last := fun h => disjoint_left.1 (gap_side hBc hq rfl) h htc
      rcases ht.1.eq_or_lt with he | hlt
      · subst t
        apply mem_insert_iff.2
        exact Or.inl (congrArg p.chart hq.2.2.2.2.1.1.2.1.symm)
      have he : t = q.last := ht.2.eq_or_lt.elim id (fun hlt' => (ht' ⟨hlt,hlt'⟩).elim)
      subst t
      exact mem_insert_of_mem _ (mem_singleton_iff.2 (congrArg p.chart hq.2.2.2.2.1.1.2.2.symm))
  · intro hz
    rw [mem_insert_iff,mem_singleton_iff] at hz
    have hE (t : ℝ) (ht : t ∈ Icc q.first q.last) (hb : t ∈ sideContacts q.side (p.branch y)) :
        p.chart ((p.branch y).run t) ∈ closure (p.chart '' onSphere q.dom) ∩ (c.trace ∩ y.trace) := by
      have ht' := Icc_subset_Icc hq.1 hq.2.2.1 ht
      have hqcl := (run_mem hq hBc.1 ht').2 ht
      have hbank : (p.branch y).run t ∈ sideShore p.side.opp := by rw [←hgap]; exact hb.2
      obtain ⟨u,hu,he⟩ := chart_bank_clock hc.1 hp hbank
      exact ⟨hcl' (mem_image_of_mem _ hqcl),he.symm ▸ N9_8.run_mem_trace c u,
        N6_6Compose.map_branch hp hy.2.1 (hy.2.2.2.1 p hp hs) (N9_8.run_mem_trace _ t)⟩
    rcases hz with h | h
    · rw [h]
      change p.chart (q.chart (pt 0)) ∈ _
      rw [hq.2.2.2.2.1.1.2.1]
      exact hE q.first (left_mem_Icc.2 hq.2.1.le) (side_contacts hq rfl).1
    · rw [h]
      change p.chart (q.chart pole) ∈ _
      rw [hq.2.2.2.2.1.1.2.2]
      exact hE q.last (right_mem_Icc.2 hq.2.1.le) (side_contacts hq rfl).2

end IGBlueprint.Lib.N5_3
