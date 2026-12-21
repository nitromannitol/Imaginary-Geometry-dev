import IGBlueprint.Lib.N5_3PairCellGeometry

set_option autoImplicit false
noncomputable section
open Set Topology

namespace IGBlueprint.Lib.N5_3
open IGBlueprint N6_6Region

/-- The untouched genuine base is also missed by the pasted neighbor. -/
theorem pasted_avoids_opposite_base {c y : Curve} {side : Side} (hy : Pasted c y side)
    {p : Pocket} (hp : p.ofChord c) (hs : p.side ≠ side) :
    Disjoint y.trace p.base := by
  rw [disjoint_left]
  intro z hz hbase
  obtain ⟨x,_,rfl⟩ := hp.2.2.2.2.2.1 hbase
  obtain ⟨U,ho,hzU,hsub⟩ := half_near (dom_region hp).1 (dom_closed hp)
    (disjoint_left.1 hp.2.2.2.2.2.2.1 hbase) (base_closure hp hbase) ((dom_in hp).trans sdiff_subset)
  obtain ⟨u,hu,hup⟩ := mem_closure_iff.1 (hy.2.2.2.2.2 hz) U ho hzU
  obtain ⟨q,hq,huq⟩ := mem_iUnion₂.1 hup
  have hcl := (hy.2.2.2.1 q hq.1 hq.2).2 huq
  obtain ⟨v,hv,hvq⟩ := mem_closure_iff.1 hcl U ho hu
  have hvp := hsub ⟨hv,(dom_in hq.1 hvq).1⟩
  have he := region_eq (dom_region hp) (dom_region hq.1) (dom_in hp) (dom_in hq.1)
    (dom_closed hp) (dom_closed hq.1) ⟨v,hvp,hvq⟩
  exact hs ((side_eq_of_pocket_region hp hq.1 he).trans hq.2)

/-- The genuine real points in the closure of an untouched cell determine
its original ray. -/
theorem untouched_real_classification {c y : Curve} {p : Pocket} (hp : p.ofChord c)
    {x : ℝ} (hx : realPt x ∈ closure (onSphere p.dom))
    (hm : realPt x ∉ c.trace ∪ y.trace) : realPt x ∈ p.base := by
  rcases closed_cases hp hx with h | h | ⟨t,_,he⟩
  · exact ((N4_5B.realPt_mem_frontier x).2 (dom_in hp h).1).elim
  · exact h
  · exact (hm (Or.inl (he ▸ N9_8.run_mem_trace c t))).elim

/-- An untouched cell has at least one real point on its genuine base
avoiding both observed paths. -/
theorem untouched_real_exists {c y : Curve} {side : Side} (hy : Pasted c y side)
    {p : Pocket} (hp : p.ofChord c) (hs : p.side ≠ side) :
    ∃ x : ℝ, realPt x ∈ closure (onSphere p.dom) ∧ realPt x ∉ c.trace ∪ y.trace := by
  obtain ⟨z,hz⟩ := pocket_base_nonempty hp
  obtain ⟨x,_,rfl⟩ := hp.2.2.2.2.2.1 hz
  exact ⟨x,base_closure hp hz,fun h => h.elim (disjoint_left.1 hp.2.2.2.2.2.2.1 hz)
    (fun hyz => disjoint_left.1 (pasted_avoids_opposite_base hy hp hs) hyz hz)⟩

/-- The genuine real points in the closure of a subdivided cell are exactly
on the original base, and can occur only on the genuine side. -/
theorem subdivided_real_classification {c y : Curve} {side : Side}
    (hy : Pasted c y side) {p q : Pocket} (hp : p.ofChord c) (hs : p.side = side)
    (hq : q.ofChord (p.branch y)) {x : ℝ}
    (hx : realPt x ∈ closure (p.chart '' onSphere q.dom))
    (hm : realPt x ∉ c.trace ∪ y.trace) :
    q.side = p.side ∧ ∃ u ∈ q.base, p.chart u = realPt x := by
  have hsub := (dom_in hq).trans sdiff_subset
  have hct := hp.2.2.2.2.1.1.1.2.mono (closure_mono hsub)
  have hcl : closure (p.chart '' onSphere q.dom) ⊆ p.chart '' closure (onSphere q.dom) :=
    closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn hct).isClosed
  obtain ⟨u,hu,he⟩ := hcl hx
  rcases closed_cases hq hu with h | h | ⟨t,_,rfl⟩
  · have hz := hp.2.2.2.2.1.1.1.1.2.2.1.mapsTo (hsub h)
    rw [he] at hz
    exact ((N4_5B.realPt_mem_frontier x).2 (dom_in hp hz).1).elim
  · refine ⟨?_,u,h,he⟩
    by_contra hn
    obtain ⟨r,hr,rfl⟩ := hq.2.2.2.2.2.1 h
    have hsign : p.side.sign*r < 0 := by
      cases hp' : p.side <;> cases hq' : q.side <;> simp_all [Side.ray,Side.sign] <;> linarith
    exact hm (Or.inl (he ▸ N6_6Compose.opp_mem hp hsign))
  · exact (hm (Or.inr (he ▸ N6_6Compose.map_branch hp hy.2.1 (hy.2.2.2.1 p hp hs)
      (N9_8.run_mem_trace _ t)))).elim

/-- A genuine subdivision has a real base point avoiding both observed paths. -/
theorem subdivided_real_exists {c y : Curve} {side : Side} (hc : c.Simple) (hy : Pasted c y side)
    {p q : Pocket} (hp : p.ofChord c) (hs : p.side = side) (hq : q.ofChord (p.branch y))
    (he : q.side = p.side) :
    ∃ x : ℝ, realPt x ∈ closure (p.chart '' onSphere q.dom) ∧ realPt x ∉ c.trace ∪ y.trace := by
  obtain ⟨u,hu⟩ := pocket_base_nonempty hq
  have hbase := N6_6Compose.composite_base hq he hu
  obtain ⟨x,_,hx⟩ := hp.2.2.2.2.2.1 hbase
  have hsub := (dom_in hq).trans sdiff_subset
  have hct := hp.2.2.2.2.1.1.1.2.mono (closure_mono hsub)
  have hw := hct.image_closure (mem_image_of_mem _ (base_closure hq hu))
  refine ⟨x,?_ ,?_⟩
  · exact hx ▸ hw
  · rw [hx]
    exact fun h => h.elim (disjoint_left.1 hp.2.2.2.2.2.2.1 hbase)
      (N6_6Compose.base_avoids hp hy.2.1 (hy.2.2.2.1 p hp hs) (pasted_local hp hc hy) hq he hu)

/-- The untouched exterior disks of the first order are precisely genuine
base subdivisions in the reversed order. -/
theorem untouched_matches_genuine {c y : Curve} {side : Side}
    (hc : c.Simple ∧ halfChord c) (hy : y.Simple ∧ halfChord y)
    (hcy : Pasted c y side) (hyc : Pasted y c side.opp)
    {p : Pocket} (hp : p.ofChord c) (hs : p.side ≠ side) :
    ∃ q r : Pocket, q.ofChord y ∧ q.side = side.opp ∧ r.ofChord (q.branch c) ∧
      r.side = q.side ∧ onSphere p.dom = q.chart '' onSphere r.dom := by
  have he := (pairCell_orders hc hy hcy hyc).1 (Or.inl ⟨p,hp,hs,rfl⟩)
  obtain ⟨x,hx,hm⟩ := untouched_real_exists hcy hp hs
  have hpx := untouched_real_classification hp hx hm
  rcases he with ⟨q,hq,hqs,he⟩ | ⟨q,r,hq,hqs,hr,he⟩
  · rw [he] at hx
    have hqx := untouched_real_classification hq hx (by rwa [union_comm])
    have hside := N6_6.side_eq_of_sign
      (N9_8.mem_physicalRay.1 (hp.2.2.2.2.2.1 hpx))
      (N9_8.mem_physicalRay.1 (hq.2.2.2.2.2.1 hqx))
    cases hside' : side <;> cases hp' : p.side <;> cases hq' : q.side <;> simp_all [Side.opp]
  · rw [he] at hx
    obtain ⟨hrq,_,_,_⟩ := subdivided_real_classification hyc hq hqs hr hx (by rwa [union_comm])
    exact ⟨q,r,hq,hqs,hr,hrq,he⟩

/-- A gap bounded by the two observed paths is a gap in either order. -/
theorem gap_matches_gap {c y : Curve} {side : Side}
    (hc : c.Simple ∧ halfChord c) (hy : y.Simple ∧ halfChord y)
    (hcy : Pasted c y side) (hyc : Pasted y c side.opp)
    {p q : Pocket} (hp : p.ofChord c) (hs : p.side = side)
    (hq : q.ofChord (p.branch y)) (hgap : q.side ≠ p.side) :
    ∃ r s : Pocket, r.ofChord y ∧ r.side = side.opp ∧ s.ofChord (r.branch c) ∧
      s.side ≠ r.side ∧ p.chart '' onSphere q.dom = r.chart '' onSphere s.dom := by
  have he := (pairCell_orders hc hy hcy hyc).1 (Or.inr ⟨p,q,hp,hs,hq,rfl⟩)
  rcases he with ⟨r,hr,hrs,he⟩ | ⟨r,s,hr,hrs,ht,he⟩
  · obtain ⟨x,hx,hm⟩ := untouched_real_exists hyc hr hrs
    rw [←he] at hx
    exact (hgap (subdivided_real_classification hcy hp hs hq hx (by rwa [union_comm])).1).elim
  · refine ⟨r,s,hr,hrs,ht,fun h => ?_,he⟩
    obtain ⟨x,hx,hm⟩ := subdivided_real_exists hy.1 hyc hr hrs ht h
    rw [←he] at hx
    exact hgap (subdivided_real_classification hcy hp hs hq hx (by rwa [union_comm])).1

end IGBlueprint.Lib.N5_3
