import IGBlueprint.Lib.N5_3HolderUnique
import IGBlueprint.Lib.N6_6Compose
import IGBlueprint.Lib.N4_5H

set_option autoImplicit false
noncomputable section
open Set Topology

namespace IGBlueprint.Lib.N5_3
open IGBlueprint N6_6Region

/-- Every point off a simple half-plane chord belongs to a physical pocket. -/
theorem exists_pocket_at {c : Curve} (hc : c.Simple ∧ halfChord c) {z : Sph}
    (hz : z ∈ half \ c.trace) : ∃ p : Pocket, p.ofChord c ∧ z ∈ onSphere p.dom := by
  obtain ⟨x,hx,rfl⟩ := hz.1
  have hx' : x ∈ H \ c.finiteTrace := ⟨hx,hz.2⟩
  obtain ⟨p,hp,he⟩ := N4_5H.all_pocket hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
    (N6_6Rec.rec_of_simple hc.1 hc.2.1 hc.2.2.1 hc.2.2.2)
    (A := connectedComponentIn (H \ c.finiteTrace) x) ⟨x,hx',rfl⟩
  exact ⟨p,hp,x,he ▸ mem_connectedComponentIn hx',rfl⟩

/-- A physical pocket has an interior base point on its specified real ray. -/
theorem pocket_base_nonempty {c : Curve} {p : Pocket} (hp : p.ofChord c) : p.base.Nonempty := by
  have hm : p.side.sign ∈ p.side.ray := by
    change 0 < p.side.sign*p.side.sign
    rw [N6_6.sign_mul_self]
    exact one_pos
  exact ⟨_,realPt p.side.sign,N9_8.mem_physicalRay.2 hm,rfl⟩

/-- Coincident physical pockets have the same genuine side. -/
theorem side_eq_of_pocket_region {c : Curve} {p q : Pocket} (hp : p.ofChord c) (hq : q.ofChord c)
    (he : onSphere p.dom = onSphere q.dom) : p.side = q.side := by
  obtain ⟨z,hz⟩ := pocket_base_nonempty hp
  obtain ⟨x,hx,rfl⟩ := hp.2.2.2.2.2.1 hz
  have hcl := base_closure hp hz
  rw [he] at hcl
  rcases closed_cases hq hcl with h | h | ⟨t,_,ht⟩
  · exact ((N4_5B.realPt_mem_frontier x).2 (dom_in hq h).1).elim
  · exact N6_6.side_eq_of_sign hx
      (N9_8.mem_physicalRay.1 (hq.2.2.2.2.2.1 h))
  · exact (disjoint_left.1 hp.2.2.2.2.2.2.1 hz (ht ▸ N9_8.run_mem_trace c t)).elim

/-- The second path misses every pocket on the untouched shore. -/
theorem pasted_avoids_opposite {c y : Curve} {side : Side} (hy : Pasted c y side)
    {p : Pocket} (hp : p.ofChord c) (hs : p.side ≠ side) :
    Disjoint y.trace (onSphere p.dom) := by
  rw [disjoint_left]
  intro z hz hpz
  obtain ⟨u,hu,hup⟩ := mem_closure_iff.1 (hy.2.2.2.2.2 hz) _ (dom_region hp).1 hpz
  obtain ⟨q,hq,huq⟩ := mem_iUnion₂.1 hup
  have hcl := (hy.2.2.2.1 q hq.1 hq.2).2 huq
  have hqmem : u ∈ onSphere q.dom := dom_closed hq.1 ⟨hcl,dom_in hp hu⟩
  have he := region_eq (dom_region hp) (dom_region hq.1) (dom_in hp) (dom_in hq.1)
    (dom_closed hp) (dom_closed hq.1) ⟨u,hu,hqmem⟩
  exact hs ((side_eq_of_pocket_region hp hq.1 he).trans hq.2)

/-- The components outside the pair are determined by the complement of both
traces. Each untouched holder component is one such component. -/
theorem untouched_cell {c y : Curve} {side : Side} (hy : Pasted c y side)
    {p : Pocket} (hp : p.ofChord c) (hs : p.side ≠ side) :
    onSphere p.dom ⊆ half \ (c.trace ∪ y.trace) ∧
      closure (onSphere p.dom) ∩ (half \ (c.trace ∪ y.trace)) ⊆ onSphere p.dom := by
  refine ⟨fun z hz => ⟨(dom_in hp hz).1,fun h => ?_⟩,fun z hz => dom_closed hp ⟨hz.1,hz.2.1,fun h => hz.2.2 (Or.inl h)⟩⟩
  exact h.elim (dom_in hp hz).2 (fun h => disjoint_left.1 (pasted_avoids_opposite hy hp hs) h hz)

/-- A point outside the holder and second path in a subdivided pocket has
a normalized preimage outside the branch. -/
theorem branch_preimage_off {c y : Curve} {side : Side} (hy : Pasted c y side)
    {p : Pocket} (hp : p.ofChord c) (hs : p.side = side) {z : Sph}
    (hz : z ∈ onSphere p.dom) (hzy : z ∉ y.trace) :
    ∃ u ∈ half \ (p.branch y).trace, p.chart u = z := by
  rw [←N9_8.image_half hp] at hz
  obtain ⟨u,hu,rfl⟩ := hz
  exact ⟨u,⟨hu,fun h => hzy (N6_6Compose.map_branch hp hy.2.1 (hy.2.2.2.1 p hp hs) h)⟩,rfl⟩

/-- Every subdivision component is a region that is relatively closed in the
complement of the two actual paths. -/
theorem subdivided_cell {c y : Curve} {side : Side} (hc : c.Simple) (hy : Pasted c y side)
    {p q : Pocket} (hp : p.ofChord c) (hs : p.side = side) (hq : q.ofChord (p.branch y)) :
    IsRegion (p.chart '' onSphere q.dom) ∧
    p.chart '' onSphere q.dom ⊆ half \ (c.trace ∪ y.trace) ∧
    closure (p.chart '' onSphere q.dom) ∩ (half \ (c.trace ∪ y.trace)) ⊆ p.chart '' onSphere q.dom := by
  have hsub := (dom_in hq).trans sdiff_subset
  have hn : pole ∉ onSphere p.dom := by rintro ⟨z,_,hz⟩; exact OnePoint.coe_ne_infty z hz
  have hchart := N17_2Comp.stripChart_comp hn hp.2.2.2.2.1 hq.2.2.2.2.1 hsub
  have hf := hy.2.2.2.1 p hp hs
  have hl := pasted_local hp hc hy
  refine ⟨hchart.1.1.1.2.1,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    have hz' := hp.2.2.2.2.1.1.1.1.2.2.1.mapsTo (hsub hz)
    refine ⟨(dom_in hp hz').1,fun h => h.elim (dom_in hp hz').2 ?_⟩
    exact N6_6Compose.chart_avoids hp hy.2.1 hf hl (subset_closure (hsub hz)) (dom_in hq hz).2 (Or.inl hz')
  · have hct := hp.2.2.2.2.1.1.1.2.mono (closure_mono hsub)
    have hcl : closure (p.chart '' onSphere q.dom) ⊆ p.chart '' closure (onSphere q.dom) :=
      closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn hct).isClosed
    rintro z ⟨hz,hzh,hmiss⟩
    obtain ⟨u,hu,rfl⟩ := hcl hz
    rcases closed_cases hq hu with h | h | ⟨t,_,rfl⟩
    · exact mem_image_of_mem _ h
    · by_cases he : q.side = p.side
      · exact (disjoint_left.1 (N6_6Compose.base_off hp) (N6_6Compose.composite_base hq he h) hzh).elim
      · obtain ⟨x,hx,rfl⟩ := hq.2.2.2.2.2.1 h
        have hx' : 0 < q.side.sign*x := hx
        have hsign : p.side.sign*x < 0 := by
          cases hp' : p.side <;> cases hq' : q.side <;> simp_all [Side.sign] <;> linarith
        exact (hmiss (Or.inl (N6_6Compose.opp_mem hp hsign))).elim
    · exact (hmiss (Or.inr (N6_6Compose.map_branch hp hy.2.1 hf (N9_8.run_mem_trace _ t)))).elim

/-- A cell obtained by conditioning one path and then its pasted neighbor. -/
def PairCell (c y : Curve) (side : Side) (D : Set Sph) : Prop :=
  (∃ p : Pocket, p.ofChord c ∧ p.side ≠ side ∧ D = onSphere p.dom) ∨
  (∃ p q : Pocket, p.ofChord c ∧ p.side = side ∧ q.ofChord (p.branch y) ∧ D = p.chart '' onSphere q.dom)

theorem pairCell_region {c y : Curve} {side : Side} (hc : c.Simple) (hy : Pasted c y side)
    {D : Set Sph} (hD : PairCell c y side D) :
    IsRegion D ∧ D ⊆ half \ (c.trace ∪ y.trace) ∧
      closure D ∩ (half \ (c.trace ∪ y.trace)) ⊆ D := by
  rcases hD with ⟨p,hp,hs,rfl⟩ | ⟨p,q,hp,hs,hq,rfl⟩
  · exact ⟨dom_region hp,untouched_cell hy hp hs⟩
  · exact subdivided_cell hc hy hp hs hq

theorem pairCell_cover {c y : Curve} {side : Side} (hc : c.Simple ∧ halfChord c) (hy : Pasted c y side)
    {z : Sph} (hz : z ∈ half \ (c.trace ∪ y.trace)) :
    ∃ D, PairCell c y side D ∧ z ∈ D := by
  obtain ⟨p,hp,hpz⟩ := exists_pocket_at hc (show z ∈ half \ c.trace from ⟨hz.1,fun h => hz.2 (Or.inl h)⟩)
  by_cases hs : p.side = side
  · obtain ⟨u,hu,he⟩ := branch_preimage_off hy hp hs hpz (fun h => hz.2 (Or.inr h))
    obtain ⟨hB,h₀,h₁,hT,_⟩ := N6_6Branch.branch_geometry hp hy.2.1 (hy.2.2.2.1 p hp hs)
    have hcB : (p.branch y).Simple ∧ halfChord (p.branch y) := by
      exact ⟨hB,h₀,h₁,hT⟩
    obtain ⟨q,hq,hqz⟩ := exists_pocket_at hcB hu
    exact ⟨_,Or.inr ⟨p,q,hp,hs,hq,rfl⟩,u,hqz,he⟩
  · exact ⟨_,Or.inl ⟨p,hp,hs,rfl⟩,hpz⟩

/-- The cells obtained in either sampling order are exactly the same
physical regions. -/
theorem pairCell_orders {c y : Curve} {side : Side}
    (hc : c.Simple ∧ halfChord c) (hy : y.Simple ∧ halfChord y)
    (hcy : Pasted c y side) (hyc : Pasted y c side.opp) {D : Set Sph} :
    PairCell c y side D ↔ PairCell y c side.opp D := by
  have aux {c y : Curve} {s t : Side} (hc : c.Simple ∧ halfChord c) (hy : y.Simple ∧ halfChord y)
      (hcy : Pasted c y s) (hyc : Pasted y c t) (hD : PairCell c y s D) : PairCell y c t D := by
    obtain ⟨hreg,hsub,hcl⟩ := pairCell_region hc.1 hcy hD
    obtain ⟨z,hz⟩ := hreg.2.nonempty
    obtain ⟨E,hE,hzE⟩ := pairCell_cover hy hyc (by simpa only [union_comm] using hsub hz)
    obtain ⟨hregE,hsubE,hclE⟩ := pairCell_region hy.1 hyc hE
    rw [union_comm] at hsubE hclE
    have he : D = E := by
      refine Subset.antisymm
        (hreg.2.isPreconnected.subset_of_closure_inter_subset hregE.1 ⟨z,hz,hzE⟩ ?_)
        (hregE.2.isPreconnected.subset_of_closure_inter_subset hreg.1 ⟨z,hzE,hz⟩ ?_)
      · exact (inter_subset_inter_right _ hsub).trans hclE
      · exact (inter_subset_inter_right _ hsubE).trans hcl
    exact he.symm ▸ hE
  exact ⟨aux hc hy hcy hyc,aux hy hc hyc hcy⟩

end IGBlueprint.Lib.N5_3
