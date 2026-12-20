import IGBlueprint.Lib.N3_2Read
import IGBlueprint.Lib.N4_5ZE
import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.AeFactor

/-! A normalized pocket on a free shore. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace IGBlueprint.Lib.N3_2
open IGBlueprint N6_6Region

theorem whole_base {c : Curve} {p : Pocket} (hp : p.ofChord c)
    (hr : Disjoint c.realTrace p.side.ray) :
    ∀ x ∈ p.side.ray, realPt x ∈ p.base := by
  let A := realPt ⁻¹' p.base
  have hAo : IsOpen A := isOpen_iff_mem_nhds.2 fun _ hx => N6_6.base_nhds hp hx
  have hs : p.side.sign ∈ p.side.ray := by
    change 0 < p.side.sign * p.side.sign
    rw [N6_6.sign_mul_self]
    norm_num
  have hne : (p.side.ray ∩ A).Nonempty := by
    have hx : p.chart (realPt p.side.sign) ∈ p.base :=
      ⟨_,⟨_,hs,rfl⟩,rfl⟩
    obtain ⟨x,hx',he⟩ := hp.2.2.2.2.2.1 hx
    exact ⟨x,hx',show realPt x ∈ p.base by rwa [he]⟩
  have hcl : closure A ∩ p.side.ray ⊆ A := by
    rintro x ⟨hx,hsx⟩
    have hi : A ⊆ realPt ⁻¹' closure (onSphere p.dom) :=
      fun _ hy => base_closure hp hy
    have hj := closure_minimal hi (isClosed_closure.preimage N6_6.isEmbedding_realPt.continuous) hx
    rcases closed_cases hp hj with h | h | ⟨t,_,ht⟩
    · exact False.elim (N15_6P.realPt_not_half x ((dom_in hp h).1))
    · exact h
    · exact False.elim (Set.disjoint_left.1 hr (show realPt x ∈ c.trace by
        rw [← ht];exact N9_8.run_mem_trace _ _) hsx)
  exact fun _ hx => (N4_5ZE.convex_ray p.side).isPreconnected.subset_of_closure_inter_subset
    hAo hne hcl hx

variable {C : Curve} {p q : Pocket} {s : Side}

theorem free_domain (ha : Disjoint C.realTrace s.ray) (hp : p.ofChord C) (hs : p.side = s)
    (hq : q.ofChord C) (ht : q.side = s) : p.dom = q.dom := by
  have hm : s.sign ∈ s.ray := by
    change 0 < s.sign * s.sign
    rw [N6_6.sign_mul_self];norm_num
  have hx : realPt s.sign ∉ C.trace := fun h => Set.disjoint_left.1 ha h hm
  have he : onSphere p.dom = onSphere q.dom :=
    region_at (dom_region hp) (dom_region hq) (dom_in hp) (dom_in hq)
      (dom_closed hp) (dom_closed hq) hx
      (base_closure hp (whole_base hp (by rwa [hs]) _ (by rwa [hs])))
      (base_closure hq (whole_base hq (by rwa [ht]) _ (by rwa [ht])))
  apply SetLike.coe_injective
  exact (Set.image_injective.mpr OnePoint.coe_injective) he

theorem free_ends (ha : Disjoint C.realTrace s.ray) (hc : C.Simple) (hc' : halfChord C)
    (hp : p.ofChord C) (hs : p.side = s) : p.entry = pt 0 ∧ p.exit = pole := by
  have h := N14_1.first_last hc hc'.1 hc'.2.1 hp (by rwa [hs])
  unfold Pocket.entry Pocket.exit
  rw [hp.2.2.2.2.1.1.2.1,hp.2.2.2.2.1.1.2.2,h.1,h.2]
  exact ⟨hc'.1,hc'.2.1⟩

theorem in_disk (hp : p.ofChord C) {Y : Curve} (hy : Y.Simple) (hy' : halfChord Y) :
    (Y.map p.chart).Simple ∧ (Y.map p.chart).start = p.entry ∧
    (Y.map p.chart).finish = p.exit ∧ (Y.map p.chart).trace ⊆ closure (onSphere p.dom) := by
  have hpc := hp.2.2.2.2.1.1.1.2
  have hpi := hp.2.2.2.2.1.2
  have hd : MapsTo p.chart (closure half) (closure (onSphere p.dom)) := by
    rw [← N6_6Branch.closed_image hp]
    exact mapsTo_image _ _
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hrep : ∀ u, Y.rep u ∈ closure half := fun u => hy'.2.2 (N17_2Chart.rep_mem_trace Y u)
  have h0 : Y.rep 0 = pt 0 := (N7_1C.rep_zero Y).trans hy'.1
  have h1 : Y.rep 1 = pole := (N7_1C.rep_one Y).trans hy'.2.1
  rw [N17_2Chart.map_eq hK hy'.2.2 hpc]
  refine ⟨N4_5B.simple_ofRaw (fun i j he =>
    N7_1C.injective_rep hy (hpi (hrep i) (hrep j) he)),?_,?_,?_⟩
  · rw [N4_3Rep.start_ofRaw]
    change p.chart (Y.rep 0) = _
    rw [h0]
    rfl
  · rw [N4_3Rep.finish_ofRaw]
    change p.chart (Y.rep 1) = _
    rw [h1]
    rfl
  · rw [N19_2.trace_ofRaw]
    rintro _ ⟨t,rfl⟩
    exact hd (hrep t)

theorem map_free_chord (ha : Disjoint C.realTrace s.ray) (hc : C.Simple) (hc' : halfChord C)
    (hp : p.ofChord C) (hs : p.side = s) {Y : Curve} (hy : Y.Simple) (hy' : halfChord Y) :
    (Y.map p.chart).Simple ∧ halfChord (Y.map p.chart) ∧
      (Y.map p.chart).trace ⊆ closure (onSphere p.dom) := by
  obtain ⟨h₀,h₁⟩ := free_ends ha hc hc' hp hs
  obtain ⟨hz,he,hf,hd⟩ := in_disk hp hy hy'
  exact ⟨hz,⟨he.trans h₀,hf.trans h₁,
    hd.trans (closure_mono ((dom_in hp).trans sdiff_subset))⟩,hd⟩

theorem free_between (ha : Disjoint C.realTrace s.ray) (hc : C.Simple) (hc' : halfChord C)
    (hp : p.ofChord C) (hs : p.side = s) {Y : Curve} (hy : Y.Simple) (hy' : halfChord Y) :
    Y.precedes p.entry p.exit ∧ Y.between p.entry p.exit = Y := by
  obtain ⟨h₀,h₁⟩ := free_ends ha hc hc' hp hs
  rw [h₀,h₁]
  refine ⟨⟨?_,?_,?_⟩,N14_1.between_chord hy hy'.1 hy'.2.1⟩
  · rw [← hy'.1];exact N9_8.run_mem_trace _ _
  · rw [← hy'.2.1];exact N9_8.run_mem_trace _ _
  · rw [N14_1.firstTime_start hy'.1,N14_1.firstTime_finish hy hy'.2.1]
    exact zero_le_one

theorem free_pasted (ha : Disjoint C.realTrace s.ray) (hc : C.Simple) (hc' : halfChord C)
    (hp : p.ofChord C) (hs : p.side = s) {Y : Curve} (hy : Y.Simple) (hy' : halfChord Y) :
    Pasted C (Y.map p.chart) s := by
  obtain ⟨hz,hz',hsub⟩ := map_free_chord ha hc hc' hp hs hy hy'
  refine ⟨hz',hz,?_,?_,?_,?_⟩
  · rintro _ ⟨h, x,hx,rfl⟩
    exact (Set.disjoint_left.1 ha h hx).elim
  · intro q hq ht
    obtain ⟨he,hb⟩ := free_between ha hc hc' hq ht hz hz'
    refine ⟨he,?_⟩
    rw [hb,← free_domain ha hp hs hq ht]
    exact hsub
  · intro q r hq ht hr hu h
    have hq' := N14_1.first_last hc hc'.1 hc'.2.1 hq (by rwa [ht])
    have hr' := N14_1.first_last hc hc'.1 hc'.2.1 hr (by rwa [hu])
    exact False.elim (by linarith [hq'.2,hr'.1])
  · intro z h
    apply subset_closure
    exact mem_iUnion.2 ⟨p,mem_iUnion.2 ⟨⟨hp,hs⟩,by
      rw [(free_between ha hc hc' hp hs hz hz').2]
      exact h⟩⟩

end IGBlueprint.Lib.N3_2
