import IGBlueprint.Lib.N14_4Pocket
import IGBlueprint.Lib.N14_1FinTstCfg
import IGBlueprint.Lib.N13_3FinGeo
import IGBlueprint.Lib.N12_1FinUse

/-!
# Node 14.4: the order of three paths

`btw_right`, `btw_left`: the charts of the two shore laws as charts between two curves.
`mid_of`: an ordered pair has a middle path between its two curves.
`right_sub`: the right curve of an ordered pair lies in the closed region right of the left one.
`region_sub`: for three ordered curves `c, a, b` the region between `a` and `b` lies in the region right of `c`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_4FinPr
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N9_4Fin IGBlueprint.Lib.N9_3Fin
open IGBlueprint.Lib.N7_3Fin (Side1 Walk Emb realPt_mem side1_incident)

variable {a b c u v : Curve}

theorem lft_of (h : OrderedPair u v) : Lft u := ⟨h.1.1, h.1.2.2.1, h.2.2.1⟩
theorem rgt_of (h : OrderedPair u v) : Rgt v := ⟨h.1.2.1, h.1.2.2.2.1, h.2.2.2⟩

theorem zero_off : pt 0 ∉ half := by
  rw [← N7_3Fin.realPt_zero]; exact N7_3Fin.realPt_not_half 0

theorem emb_of {s : Side} {z : Curve} {Φ : SphereMap} (h : Cfg s z Φ) : Emb Φ :=
  ⟨h.cont, h.inj, h.pole, h.up, h.cht.diff⟩

/-- The chart between a left curve and the right wall. -/
theorem btw_right (h : Lft u) : Btw u (alongRay .right) (betweenChart u (alongRay .right)) := by
  have C := cfg_right h
  exact ⟨emb_of C, C.zero, C.crv, C.wall.trans (ray_open_trace .right).symm⟩

/-- The chart between the left wall and a right curve. -/
theorem btw_left (h : Rgt v) : Btw (alongRay .left) v (betweenChart (alongRay .left) v) := by
  have C := cfg_left h
  exact ⟨emb_of C, C.zero, C.wall.trans (ray_open_trace .left).symm, C.crv⟩

/-- **There is a middle path between the two curves of an ordered pair.** -/
theorem mid_of (h : usable (u, v)) : ∃ y, Middle y ∧ Shield .left y u ∧ Shield .right y v ∧
    y.openTrace ⊆ betweenChart u v '' half := by
  have B := N13_1Fin.btw_of_usable h
  have hF : N12_1Fin.ChF (betweenChart u v) := ⟨B.emb.cht, B.zero, B.emb.inf⟩
  have hy := N12_1Fin.mid_image hF N12_1Fin.axis_middle
  have hs : (N1_2.axisCurve.map (betweenChart u v)).openTrace ⊆ betweenChart u v '' half := by
    have hax := N12_1Fin.axis_middle
    rw [(N14_1.map_inj isClosed_closure.isCompact hax.1.2.2 B.emb.cont B.emb.inj hax.2.1).2.1]
    exact image_mono hax.2.2
  have hG := N13_3Fin.gp_region h hy hs
  exact ⟨_, hy, hG.1.2, hG.2.2, hs⟩

/-- The pocket right of a left curve. -/
theorem side_right (h : Lft u) : Side1 .left u (incident u Side.right.sign) := by
  refine (side1_incident (s := .left) ⟨h.chord.1, h.chord.2.2, disjoint_left.2 fun p hp hr => ?_⟩ h.simple h.chord.2.1).2
  rcases trace_split u hp with h1 | h1 | h1
  · exact disjoint_left.1 h.off h1 hr
  · obtain ⟨x, hx, e⟩ := hr
    rw [h1, h.chord.1] at e
    have : x = 0 := Complex.ofReal_injective (OnePoint.coe_injective e)
    subst this
    exact absurd (show 0 < Side.left.opp.sign * 0 from hx) (by simp)
  · obtain ⟨x, hx, e⟩ := hr
    rw [h1, h.chord.2.1] at e
    exact OnePoint.coe_ne_infty _ e

/-- The closed pocket right of a left curve, in the chart of the shore law. -/
theorem closure_right (h : Lft u) :
    closure (onSphere (incident u Side.right.sign).dom) ⊆ betweenChart u (alongRay .right) '' closure half := by
  have S := side_right h
  have B : Btw u (alongRay .right) (incident u Side.right.sign).chart := by
    refine ⟨S.emb, S.ends.1, S1.bank_opp S, ?_⟩
    have := S.base
    rw [Pocket.base, S.side] at this
    exact this.trans (ray_open_trace .right).symm
  rw [S1.closure_dom S]
  obtain ⟨r, hr, e⟩ := N13_1Fin.btw_unique B (btw_right h)
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨_, (Emb.aff hr 0).maps hp, (e hp).symm⟩

/-- **The right curve of an ordered pair is right of the left one.** -/
theorem right_sub (h : OrderedPair u v) : v.trace ⊆ betweenChart u (alongRay .right) '' closure half := by
  obtain ⟨y, hy, h1, h2, -⟩ := mid_of h.1
  exact h2.sub.trans ((h1.far hy (side_right (lft_of h))).trans (closure_right (lft_of h)))

/-- The middle curve of three is a middle path, and the outer ones are its shields. -/
theorem middle_of (h1 : OrderedPair c a) (h2 : OrderedPair a b) : Middle a := by
  refine ⟨h1.1.2.1, h1.1.2.2.2.1, fun p hp => ?_⟩
  have hp' := h1.1.2.1.2.2 (N14_1.openTrace_subset_trace a hp)
  rcases N7_3Fin.closed_cases hp' with h | rfl | ⟨x, rfl⟩
  · exact h
  · rw [openTrace_simple h1.1.2.2.2.1] at hp
    exact absurd (Or.inr h1.1.2.1.2.1.symm) hp.2
  · rcases lt_trichotomy x 0 with hx | rfl | hx
    · exact absurd ⟨x, by show 0 < (-1 : ℝ) * x; linarith, rfl⟩ (disjoint_left.1 h1.2.2.2 hp)
    · rw [openTrace_simple h1.1.2.2.2.1] at hp
      exact absurd (Or.inl (by rw [show a.start = pt 0 from h1.1.2.1.1]; simp [realPt])) hp.2
    · exact absurd ⟨x, by show 0 < (1 : ℝ) * x; linarith, rfl⟩ (disjoint_left.1 h2.2.2.1 hp)

theorem left_closure (h1 : OrderedPair c a) (ha : Middle a) :
    c.trace ⊆ closure (onSphere (incident a Side.left.sign).dom) := by
  obtain ⟨y, hy, s1, s2, -⟩ := mid_of h1.1
  exact s1.sub.trans (s2.far hy (middle_side1 ha .right))

/-- **The region between the last two of three ordered curves is right of the first one.** -/
theorem region_sub (h1 : OrderedPair c a) (h2 : OrderedPair a b) :
    betweenChart a b '' half ⊆ betweenChart c (alongRay .right) '' half := by
  have ha := middle_of h1 h2
  have B := N13_1Fin.btw_of_usable h2.1
  have L := left_closure h1 ha
  have S := middle_side1 ha .left
  change Side1 .left a (incident a Side.right.sign) at S
  have hoff : ∀ q ∈ half, betweenChart a b q ∉ a.trace ∪ b.trace := by
    intro q hq h
    change _ ∈ (a, b).1.trace ∪ (a, b).2.trace at h
    rw [← B.rim h2.1.1 h2.1.2.1] at h
    obtain ⟨r, hr, e⟩ := h
    exact hr.2 (B.emb.inj (subset_closure hq) hr.1 e.symm ▸ hq)
  have hdis : Disjoint (betweenChart a b '' half) a.trace := by
    refine disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩ h
    exact hoff q hq (Or.inl h)
  -- the region is in the right pocket of `a`
  have hdom : betweenChart a b '' half ⊆ (incident a Side.right.sign).chart '' half := by
    refine N12_1Fin.side1_meet S B.emb.up.image_subset
      (N1_2.isRegion_half.2.isPreconnected.image _ (B.emb.cont.mono subset_closure)) hdis ?_
    obtain ⟨y, hy, s1, -, s3⟩ := mid_of h2.1
    have ht : y.run (1 / 2) ∈ y.openTrace := ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    have ht1 : y.run (1 / 2) ∈ closure (onSphere (incident a Side.right.sign).dom) := by
      refine s1.far hy S ?_
      have Sy := middle_side1 hy .left
      rw [S1.closure_dom Sy]
      have e := S1.bank_opp Sy
      rw [← e] at ht
      obtain ⟨_, ⟨x, -, rfl⟩, hx⟩ := ht
      exact ⟨_, realPt_mem x, hx⟩
    refine ⟨y.run (1 / 2), s3 ht, ?_⟩
    rw [S.image]
    rcases S1.closure_cases S ht1 with h | ⟨x, -, h⟩ | h
    · exact h
    · exact absurd (hy.2.2 ht) (h ▸ N7_3Fin.realPt_not_half x)
    · exact absurd h (disjoint_left.1 hdis (s3 ht))
  intro p hp
  have hp1 : p ∈ closure (onSphere (incident a Side.right.sign).dom) := by
    rw [← S.image]; exact subset_closure (hdom hp)
  have hpa : p ∉ a.trace := disjoint_left.1 hdis hp
  have hph : p ∈ half := B.emb.up.image_subset hp
  -- `a` is a right shield of a path right of `c`
  have hpc : p ∈ betweenChart c (alongRay .right) '' closure half := by
    refine closure_right (lft_of h1) ?_
    have hs : Shield .left a c := ⟨h1.1.1, h1.1.2.2.1, disjoint_left.2 fun q hq hqa => ?_, L⟩
    · exact hs.far ha (side_right (lft_of h1)) hp1
    · rcases trace_split c hq with h | h | h
      · exact disjoint_left.1 h1.2.1 h hqa
      · rw [h, show c.start = pt 0 from h1.1.1.1] at hqa
        exact zero_off (ha.2.2 hqa)
      · rw [h, show c.finish = pole from h1.1.1.2.1] at hqa
        exact N17_2Comp.pole_not_mem_half (ha.2.2 hqa)
  have Bc := btw_right (lft_of h1)
  obtain ⟨q, hq, rfl⟩ := hpc
  by_cases hqh : q ∈ half
  · exact ⟨q, hqh, rfl⟩
  exfalso
  have hr : betweenChart c (alongRay .right) q ∈ c.trace ∪ (alongRay .right).trace := by
    rw [← Bc.rim h1.1.1 (ray_chord .right)]; exact ⟨q, ⟨hq, hqh⟩, rfl⟩
  rcases hr with h | h
  · exact hpa (pockets_meet ha .left (L h) hp1)
  · rcases trace_split _ h with h | h | h
    · rw [ray_open_trace] at h
      obtain ⟨x, -, e⟩ := h
      exact N7_3Fin.realPt_not_half x (e ▸ hph)
    · rw [h, (ray_chord .right).1] at hph
      exact zero_off hph
    · rw [h, (ray_chord .right).2.1] at hph
      exact N17_2Comp.pole_not_mem_half hph

end IGBlueprint.Lib.N14_4FinPr
