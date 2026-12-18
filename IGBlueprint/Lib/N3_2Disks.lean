import IGBlueprint.Lib.N3_2ShoreGap

/-! Each component can be sampled just once, regardless of its chart.
A rational time in its open contact gap identifies its domain. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N3_2
open N6_6Region

variable {c : Curve} {p q : Pocket}

theorem dom_of_times (hc : Free c) (hp : p.ofChord c) (hs : p.side = .left)
    (hq : q.ofChord c) (ht : q.side = .left)
    (hf : p.first = q.first) (hl : p.last = q.last) : p.dom = q.dom := by
  obtain ⟨a,b⟩ := left_contacts hp hs
  obtain ⟨r,hr⟩ := nonempty_Ioo.2 (contact_order hc a b hp.2.1)
  change r ∈ Ioo (heightOf (c.run p.first)) (heightOf (c.run p.last)) at hr
  have hr' := hr
  rw [← height_base hc hp hs] at hr
  rw [hf,hl,← height_base hc hq ht] at hr'
  obtain ⟨z,hz,rfl⟩ := hr
  obtain ⟨u,hu,he⟩ := hr'
  have e := height_inj (left_base hq ht hu) (left_base hp hs hz) he
  subst u
  obtain ⟨x,_,rfl⟩ := hp.2.2.2.2.2.1 hz
  have hm : realPt x ∉ c.trace := disjoint_left.1 hp.2.2.2.2.2.2.1 hz
  have heq := region_at (dom_region hp) (dom_region hq) (dom_in hp) (dom_in hq)
    (dom_closed hp) (dom_closed hq) hm (base_closure hp hz) (base_closure hq hu)
  apply SetLike.coe_injective
  exact (Set.image_injective.mpr OnePoint.coe_injective) heq

theorem times_of_dom (hc : Free c) (hp : p.ofChord c) (hq : q.ofChord c) (h : p.dom = q.dom) :
    p.first = q.first ∧ p.last = q.last := by
  obtain ⟨hf,hl⟩ := same_ends hp hq hc.1 (congrArg onSphere h)
  unfold Pocket.entry at hf
  unfold Pocket.exit at hl
  rw [hp.2.2.2.2.1.1.2.1,hq.2.2.2.2.1.1.2.1] at hf
  rw [hp.2.2.2.2.1.1.2.2,hq.2.2.2.2.1.1.2.2] at hl
  have hf' {r : Pocket} (hr : r.ofChord c) : r.first ∈ unitInterval := ⟨hr.1,hr.2.1.le.trans hr.2.2.1⟩
  have hl' {r : Pocket} (hr : r.ofChord c) : r.last ∈ unitInterval := ⟨hr.1.trans hr.2.1.le,hr.2.2.1⟩
  exact ⟨hc.1 (hf' hp) (hf' hq) hf,hc.1 (hl' hp) (hl' hq) hl⟩

theorem dom_of_overlap (hc : Free c) (hp : p.ofChord c) (hs : p.side = .left)
    (hq : q.ofChord c) (ht : q.side = .left) {t : ℝ}
    (hu : t ∈ Ioo p.first p.last) (hv : t ∈ Ioo q.first q.last) : p.dom = q.dom := by
  have h := disjoint_left.1 (gap_left hc hp hs)
  have h' := disjoint_left.1 (gap_left hc hq ht)
  obtain ⟨a,b⟩ := left_contacts hp hs
  obtain ⟨a',b'⟩ := left_contacts hq ht
  exact dom_of_times hc hp hs hq ht
    (le_antisymm (le_of_not_gt fun e => h' ⟨e,hu.1.trans hv.2⟩ a)
      (le_of_not_gt fun e => h ⟨e,hv.1.trans hu.2⟩ a'))
    (le_antisymm (le_of_not_gt fun e => h ⟨hu.1.trans hv.2,e⟩ b')
      (le_of_not_gt fun e => h' ⟨hv.1.trans hu.2,e⟩ b))

def Disks (c : Curve) := {U : Window // ∃ p : Pocket, p.ofChord c ∧ p.side = .left ∧ p.dom = U}

def representative (i : Disks c) : Pocket := Classical.choose i.property

theorem rep_info (i : Disks c) :
    (representative i).ofChord c ∧ (representative i).side = .left ∧
      (representative i).dom = i.val := Classical.choose_spec i.property

theorem countable_disks (hc : Free c) : Countable (Disks c) := by
  have h (i : Disks c) := exists_rat_btwn (rep_info i).1.2.1
  choose r hr using h
  refine Function.Injective.countable (f := r) ?_
  intro i j hij
  have hi := hr i
  rw [hij] at hi
  have he := dom_of_overlap hc (rep_info i).1 (rep_info i).2.1
    (rep_info j).1 (rep_info j).2.1 hi (hr j)
  rw [(rep_info i).2.2,(rep_info j).2.2] at he
  exact Subtype.ext he

end IGBlueprint.Lib.N3_2
