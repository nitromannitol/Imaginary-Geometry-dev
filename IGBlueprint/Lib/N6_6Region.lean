import IGBlueprint.Lib.N6_6Branch
import IGBlueprint.Lib.N15_1Simple

/-! Comparing pocket domains by their incident boundary point. -/

set_option autoImplicit false
noncomputable section

open Set Metric
namespace IGBlueprint.Lib.N6_6Region

variable {C : Curve} {p q : Pocket} {x : ℝ} {D E : Region}

theorem dom_in (hp : p.ofChord C) : onSphere p.dom ⊆ half \ C.trace := by
  rintro _ ⟨z, hz, rfl⟩
  have h := N9_8.dom_subset hp hz
  exact ⟨N4_5.pt_mem_half h.1, h.2⟩

theorem dom_region (hp : p.ofChord C) : IsRegion (onSphere p.dom) :=
  hp.2.2.2.2.1.1.1.1.2.1

theorem base_closure (hp : p.ofChord C) : p.base ⊆ closure (onSphere p.dom) := by
  rw [← N6_6Branch.closed_image hp]
  rintro _ ⟨_, ⟨u, _, rfl⟩, rfl⟩
  exact mem_image_of_mem _ (N9_8.realPt_mem_closure_half u)

/-- Every point of the closed disk lies in its interior, on its real base or on the holder arc. -/
theorem closed_cases (hp : p.ofChord C) {z : Sph} (hz : z ∈ closure (onSphere p.dom)) :
    z ∈ onSphere p.dom ∨ z ∈ p.base ∨ z ∈ C.run '' Icc p.first p.last := by
  rw [← N6_6Branch.closed_image hp] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  by_cases h : w ∈ half
  · left
    rw [← N9_8.image_half hp]
    exact mem_image_of_mem _ h
  right
  have hchart := hp.2.2.2.2.1.1
  by_cases hi : w = pole
  · subst w
    exact Or.inr ⟨_, right_mem_Icc.2 hp.2.1.le, hchart.2.2.symm⟩
  obtain ⟨t, rfl⟩ := N4_5B.frontier_real ⟨hw,h⟩ hi
  by_cases ht : t = 0
  · subst t
    rw [show realPt 0 = pt 0 by simp [realPt]]
    exact Or.inr ⟨_, left_mem_Icc.2 hp.2.1.le, hchart.2.1.symm⟩
  rcases N4_5H.ray_cases p.side ht with hu | hu
  · exact Or.inl ⟨_, ⟨t, hu, rfl⟩, rfl⟩
  right
  have hz : p.chart (realPt t) ∈ bank p.chart p.side.opp := ⟨_, ⟨t, hu, rfl⟩, rfl⟩
  rw [hp.2.2.2.2.2.2.2.1] at hz
  rw [← N15_1.trace_part C hp.1 hp.2.1.le hp.2.2.1]
  exact image_mono Ioo_subset_Icc_self hz

theorem dom_closed (hp : p.ofChord C) :
    closure (onSphere p.dom) ∩ (half \ C.trace) ⊆ onSphere p.dom := by
  rintro z ⟨hz, hh, hn⟩
  rcases closed_cases hp hz with h | h | ⟨t, -, rfl⟩
  · exact h
  · obtain ⟨t, -, rfl⟩ := hp.2.2.2.2.2.1 h
    exact ((N4_5B.realPt_mem_frontier t).2 hh).elim
  · exact (hn (N9_8.run_mem_trace C t)).elim

theorem region_eq (hd : IsRegion D) (he : IsRegion E)
    (hd' : D ⊆ half \ C.trace) (he' : E ⊆ half \ C.trace)
    (hD : closure D ∩ (half \ C.trace) ⊆ D)
    (hE : closure E ∩ (half \ C.trace) ⊆ E) (hi : (D ∩ E).Nonempty) : D = E := by
  refine Subset.antisymm
    (hd.2.isPreconnected.subset_of_closure_inter_subset he.1 hi ?_)
    (he.2.isPreconnected.subset_of_closure_inter_subset hd.1 (by rwa [inter_comm]) ?_)
  · exact (inter_subset_inter_right _ hd').trans hE
  · exact (inter_subset_inter_right _ he').trans hD

/-- An incident region contains the upper half of a neighbourhood of the mark. -/
theorem half_near (hd : IsOpen D) (hD : closure D ∩ (half \ C.trace) ⊆ D)
    (hx : realPt x ∉ C.trace) (hxD : realPt x ∈ closure D) (hd' : D ⊆ half) :
    ∃ U : Region, IsOpen U ∧ realPt x ∈ U ∧ U ∩ half ⊆ D := by
  have hcl : IsClosed C.finiteTrace := (N9_8.isClosed_trace C).preimage OnePoint.continuous_coe
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl (x:ℂ) hx
  let U := pt '' Metric.ball (x:ℂ) ε
  have ho : IsOpen U := OnePoint.isOpenMap_coe _ Metric.isOpen_ball
  have hxu : realPt x ∈ U := ⟨_, Metric.mem_ball_self hε, rfl⟩
  refine ⟨U, ho, hxu, ?_⟩
  have heq : U ∩ half = pt '' (Metric.ball (x:ℂ) ε ∩ IGBlueprint.H) := by
    unfold U half
    exact (Set.image_inter (show Function.Injective pt from OnePoint.coe_injective)).symm
  have hcon : IsPreconnected (U ∩ half) := by
    rw [heq]
    exact ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected.image pt
      OnePoint.continuous_coe.continuousOn
  obtain ⟨y, hyU, hyD⟩ := mem_closure_iff.1 hxD U ho hxu
  refine hcon.subset_of_closure_inter_subset hd ⟨y, ⟨hyU, hd' hyD⟩, hyD⟩ ?_
  rintro _ ⟨hz, ⟨z, hzB, rfl⟩, hzh⟩
  exact hD ⟨hz, hzh, hball hzB⟩

theorem region_at (hd : IsRegion D) (he : IsRegion E)
    (hd' : D ⊆ half \ C.trace) (he' : E ⊆ half \ C.trace)
    (hD : closure D ∩ (half \ C.trace) ⊆ D)
    (hE : closure E ∩ (half \ C.trace) ⊆ E)
    (hx : realPt x ∉ C.trace) (hxD : realPt x ∈ closure D) (hxE : realPt x ∈ closure E) :
    D = E := by
  obtain ⟨U, ho, hu, hsub⟩ := half_near hd.1 hD hx hxD (hd'.trans sdiff_subset)
  obtain ⟨y, hyU, hyE⟩ := mem_closure_iff.1 hxE U ho hu
  exact region_eq hd he hd' he' hD hE ⟨y, hsub ⟨hyU, (he' hyE).1⟩, hyE⟩


/-- The times on the holder in the closed pocket are precisely its defining interval. -/
theorem run_mem (hp : p.ofChord C) (hs : C.Simple) {t : ℝ} (ht : t ∈ unitInterval) :
    C.run t ∈ closure (onSphere p.dom) ↔ t ∈ Icc p.first p.last := by
  constructor
  · intro h
    rcases closed_cases hp h with h | h | ⟨u,hu,he⟩
    · exact ((dom_in hp h).2 (N9_8.run_mem_trace C t)).elim
    · exact (disjoint_left.1 hp.2.2.2.2.2.2.1 h (N9_8.run_mem_trace C t)).elim
    · have hu' := Icc_subset_Icc hp.1 hp.2.2.1 hu
      exact hs hu' ht he ▸ hu
  intro h
  have hm : C.run t ∈ (p.arc C).trace := by
    rw [Pocket.arc, N15_1.trace_part C hp.1 hp.2.1.le hp.2.2.1]
    exact mem_image_of_mem _ h
  rw [← N6_6Branch.closed_image hp]
  obtain ⟨u, hu, he⟩ := hm
  have hchart := hp.2.2.2.2.1.1
  rcases hu.1.eq_or_lt with h0 | h0
  · subst u
    refine ⟨_, N6_6.pt_zero_mem_closure_half, hchart.2.1.trans ?_⟩
    change (C.part p.first p.last).start = _ at he
    rw [N4_5B.part_eq, N4_3Rep.start_ofRaw] at he
    change C.run (p.first + (p.last-p.first)*0) = _ at he
    simpa using he
  rcases hu.2.eq_or_lt with h1 | h1
  · subst u
    refine ⟨_, N4_5.pole_mem_closure_half, hchart.2.2.trans ?_⟩
    change (C.part p.first p.last).finish = _ at he
    rw [N4_5B.part_eq, N4_3Rep.finish_ofRaw] at he
    change C.run (p.first + (p.last-p.first)*1) = _ at he
    simpa using he
  have ho : C.run t ∈ (p.arc C).openTrace := ⟨u, ⟨h0,h1⟩, he⟩
  rw [← hp.2.2.2.2.2.2.2.1] at ho
  obtain ⟨_, ⟨v, -, rfl⟩, hv⟩ := ho
  exact ⟨_, N9_8.realPt_mem_closure_half v, hv⟩

theorem same_ends (hp : p.ofChord C) (hq : q.ofChord C) (hs : C.Simple)
    (h : onSphere p.dom = onSphere q.dom) : p.entry = q.entry ∧ p.exit = q.exit := by
  have hsub : ∀ {a b : Pocket}, a.ofChord C → b.ofChord C →
      onSphere a.dom = onSphere b.dom → Icc a.first a.last ⊆ Icc b.first b.last := by
    intro a b ha hb hd t ht
    have ht' := Icc_subset_Icc ha.1 ha.2.2.1 ht
    rwa [← run_mem hb hs ht', ← hd, run_mem ha hs ht']
  have he := Set.Subset.antisymm (hsub hp hq h) (hsub hq hp h.symm)
  have hfl := (Set.Icc_eq_Icc_iff hp.2.1.le).mp he
  unfold Pocket.entry Pocket.exit
  rw [hp.2.2.2.2.1.1.2.1, hq.2.2.2.2.1.1.2.1, hp.2.2.2.2.1.1.2.2,
    hq.2.2.2.2.1.1.2.2, hfl.1, hfl.2]
  exact ⟨rfl,rfl⟩

/-- No part pasted in another component can enter the present disk or its open base. -/
theorem pasted_local {Y : Curve} {s : Side} (hp : p.ofChord C) (hs : C.Simple)
    (hy : Pasted C Y s) :
    Y.trace ∩ (onSphere p.dom ∪ p.base) ⊆ (Y.between p.entry p.exit).trace := by
  rintro z ⟨hz, hloc⟩
  have hnear : ∃ U : Region, IsOpen U ∧ z ∈ U ∧ U ∩ half ⊆ onSphere p.dom := by
    rcases hloc with h | h
    · exact ⟨_, (dom_region hp).1, h, inter_subset_left⟩
    obtain ⟨t, -, ht⟩ := hp.2.2.2.2.2.1 h
    subst z
    exact half_near (dom_region hp).1 (dom_closed hp)
      (fun he => disjoint_left.1 hp.2.2.2.2.2.2.1 h he)
      (base_closure hp h) ((dom_in hp).trans sdiff_subset)
  obtain ⟨U,ho,hzu,hsub⟩ := hnear
  by_contra hn
  have closed := N9_8.isClosed_trace (Y.between p.entry p.exit)
  obtain ⟨w, ⟨hwU,hwout⟩, hw⟩ := mem_closure_iff.1 (hy.2.2.2.2.2 hz) _
    (ho.inter closed.isOpen_compl) ⟨hzu, hn⟩
  obtain ⟨r,hr,hw⟩ := mem_iUnion₂.1 hw
  have hf := hy.2.2.2.1 r hr.1 hr.2
  obtain ⟨a,haU,ha⟩ := mem_closure_iff.1 (hf.2 hw) U ho hwU
  have hd := region_eq (dom_region hp) (dom_region hr.1) (dom_in hp) (dom_in hr.1)
    (dom_closed hp) (dom_closed hr.1) ⟨a, hsub ⟨haU, (dom_in hr.1 ha).1⟩, ha⟩
  obtain ⟨he,hx⟩ := same_ends hp hr.1 hs hd
  exact hwout (by rw [he,hx]; exact hw)
end IGBlueprint.Lib.N6_6Region
