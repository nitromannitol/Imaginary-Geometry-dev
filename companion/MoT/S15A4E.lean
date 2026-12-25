import IGBlueprint.Lib.N19_4FinRim
import IGBlueprint.Lib.N56_3FinStrand
import IGBlueprint.Lib.N69_3FinJhl
import IGBlueprint.Lib.N77_3FinSecond
import IGBlueprint.Lib.N79_1FstGen
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.Lib.N80_4FinChn
import MoT.S15A4D
import MoT.S12GB

/-!
# 15.A42, part E: the beads in the gaps of the stub

A bead on the left of the chord `c` whose last point is on the stub lies in the smaller half-disk, and it is the component of the half-disk without the
stub which contains `base k t`, for every `t` in its real interval. Each gap of the stub is the interval of such a bead.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A4

open MoT.Anc MoT.S05M2
open IGBlueprint.Lib.N5_3Fin (Good)

variable {c : Curve} {q : Pocket} {r x y t : ℝ}

theorem real_notMem_H (t : ℝ) : (t : ℂ) ∉ H := fun h => (N4_5B.realPt_mem_frontier t).2 ⟨_, h, rfl⟩

theorem dom_H (hq : q.ofChord c) {z : ℂ} (hz : z ∈ points q.dom) : z ∈ H ∧ pt z ∉ c.trace := by
  obtain ⟨⟨w, hw, e⟩, h2⟩ := N6_6Region.dom_in hq (mem_image_of_mem pt hz)
  exact ⟨OnePoint.coe_injective e ▸ hw, h2⟩

/-- A connected set of the half-plane which meets a bead and avoids the arc of the bead lies in the bead. -/
theorem sub_dom (hq : q.ofChord c) {D : Set ℂ} (hD : IsPreconnected D) (hH : D ⊆ H) (hne : (D ∩ points q.dom).Nonempty)
    (hu : ∀ u ∈ Icc q.first q.last, ∀ z ∈ D, c.run u ≠ pt z) : D ⊆ points q.dom := by
  refine hD.subset_of_closure_inter_subset q.dom.isOpen hne ?_
  rintro z ⟨hz, hzD⟩
  rcases N6_6Region.closed_cases hq (S12G.closure_points.1 hz) with h | h | ⟨u, hu', h⟩
  · obtain ⟨w, hw, e⟩ := h
    exact OnePoint.coe_injective e ▸ hw
  · obtain ⟨t, -, e⟩ := hq.2.2.2.2.2.1 h
    exact absurd (hH hzD) (OnePoint.coe_injective e ▸ real_notMem_H t)
  · exact absurd h (hu u hu' z hzD)

/-- What is needed of a bead on the left whose last point is on the stub. -/
structure InStub (c : Curve) (r : ℝ) (q : Pocket) (x y : ℝ) : Prop where
  chord : q.ofChord c
  side : q.side = .left
  nonneg : 0 ≤ x
  lt : x < y
  le : y ≤ 3 * r / 5
  first : c.run q.first = realPt (-x)
  last : c.run q.last = realPt (-y)
  bank : q.base = realPt '' Ioo (-y) (-x)
  arc : ∀ u ∈ Icc q.first q.last, c.run u ∈ (c.stub r).trace
  sub : points q.dom ⊆ Metric.closedBall 0 (3 * r / 5)

theorem inStub (hc : Good c) (hr : 0 < r) (hr' : r ≤ 1) (hq : q.ofChord c) (hs : q.side = .left)
    (hl : c.run q.last ∈ (c.stub r).trace) : ∃ x y, InStub c r q x y := by
  obtain ⟨T, hT, h1, h2⟩ := stub_spec hc.2.1 hr hr'
  have hq' := hq
  obtain ⟨q0, q1, q2, -⟩ := hq
  have hlT : q.last ≤ T := by
    rw [h1] at hl
    obtain ⟨u, hu, e⟩ := hl
    exact hc.1 ⟨hu.1, hu.2.trans hT.2⟩ ⟨q0.trans q1.le, q2⟩ e ▸ hu.2
  have harc : ∀ u ∈ Icc q.first q.last, c.run u ∈ (c.stub r).trace := fun u hu => by
    rw [h1]; exact mem_image_of_mem _ ⟨q0.trans hu.1, hu.2.trans hlT⟩
  have hball : ∀ u ∈ Icc q.first q.last, c.run u ∈ pt '' Metric.closedBall (0 : ℂ) (3 * r / 5) := fun u hu =>
    h2 u ⟨q0.trans hu.1, hu.2.trans hlT⟩
  have hnp : ∀ u ∈ Icc q.first q.last, c.run u ≠ pole := fun u hu e => by
    obtain ⟨z, -, h⟩ := hball u hu
    exact OnePoint.coe_ne_infty z (h.trans e)
  obtain ⟨a, ha, ea, h3⟩ := (S12G.pocket_shape hc hq').interval
  rcases h3 with ⟨h3, -⟩ | ⟨-, b, hab, eb, hB, -⟩
  · exact absurd (h3 ▸ hc.2.2.1) (hnp _ ⟨q1.le, le_rfl⟩)
  rw [hs] at ha hab hB
  simp only [Side.sign, neg_mul, one_mul] at ha hab hB
  have hb : -b ≤ 3 * r / 5 := by
    obtain ⟨z, hz, e⟩ := hball _ (right_mem_Icc.2 q1.le)
    have e' : z = (b : ℂ) := OnePoint.coe_injective (e.trans eb)
    rw [e', mem_closedBall_zero_iff, Complex.norm_real] at hz
    exact (neg_le_abs b).trans hz
  have hbase : q.base = realPt '' Ioo b a := by
    rw [hB]; congr 1; ext z; exact ⟨fun h => ⟨neg_lt_neg_iff.1 h.2, neg_lt_neg_iff.1 h.1⟩, fun h => ⟨neg_lt_neg h.2, neg_lt_neg h.1⟩⟩
  have hbd : Bornology.IsBounded (points q.dom) := by
    refine S12G.bounded_of_pole fun hp => ?_
    rcases N6_6Region.closed_cases hq' hp with h | h | ⟨u, hu, h⟩
    · obtain ⟨z, -, e⟩ := h; exact OnePoint.coe_ne_infty z e
    · rw [hbase] at h; obtain ⟨z, -, e⟩ := h; exact OnePoint.coe_ne_infty _ e
    · exact hnp u hu h
  have hfr : ∀ z ∈ frontier (points q.dom), ‖z‖ ≤ 3 * r / 5 := fun z hz => by
    rcases N6_6Region.closed_cases hq' (S12G.closure_points.1 (frontier_subset_closure hz)) with h | h | ⟨u, hu, h⟩
    · obtain ⟨w, hw, e⟩ := h
      exact absurd (OnePoint.coe_injective e ▸ hw) (by rw [show frontier (points q.dom) = closure (points q.dom) \ points q.dom from q.dom.isOpen.frontier_eq] at hz; exact hz.2)
    · rw [hbase] at h
      obtain ⟨v, hv, e⟩ := h
      rw [← OnePoint.coe_injective e, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [hv.2] : v < 0)]
      linarith [hv.1]
    · obtain ⟨w, hw, e⟩ := hball u hu
      rw [← OnePoint.coe_injective (e.trans h)]
      exact mem_closedBall_zero_iff.1 hw
  have hsub : points q.dom ⊆ Metric.closedBall 0 (3 * r / 5) := fun z hz => by
    obtain ⟨w, hw, hm⟩ := Complex.exists_mem_frontier_isMaxOn_norm hbd ⟨z, hz⟩ (f := fun w : ℂ => w) (differentiable_id.diffContOnCl)
    exact mem_closedBall_zero_iff.2 ((hm (subset_closure hz)).trans (hfr w hw))
  exact ⟨-a, -b, hq', hs, ha, hab, hb, by rw [ea, neg_neg], by rw [eb, neg_neg], by rw [neg_neg, neg_neg, hbase], harc, hsub⟩

namespace InStub

variable (h : InStub c r q x y)

include h

theorem free (ht : t ∈ Ioo x y) : realPt (-t) ∉ c.trace := fun hc =>
  disjoint_left.1 h.chord.2.2.2.2.2.2.1 (by rw [h.bank]; exact ⟨-t, ⟨neg_lt_neg ht.2, neg_lt_neg ht.1⟩, rfl⟩) hc

theorem con_x : Con (c.stub r) x := by
  show _ ∈ _; rw [← h.first]; exact h.arc _ ⟨le_rfl, h.chord.2.1.le⟩

theorem con_y : Con (c.stub r) y := by
  show _ ∈ _; rw [← h.last]; exact h.arc _ ⟨h.chord.2.1.le, le_rfl⟩

theorem not_con (hk : (c.stub r).trace ⊆ c.trace) (ht : t ∈ Ioo x y) : ¬ Con (c.stub r) t := fun hc => h.free ht (hk hc)

theorem dom_eq {z : ℂ} (hr : 0 < r) (hk : (c.stub r).trace ⊆ c.trace) (hz : z ∈ points q.dom) :
    points (cpt (off r (c.stub r)) z) = points q.dom := by
  have h1 : points q.dom ⊆ points (off r (c.stub r)) := fun w hw => by
    rw [points_off, points_ballWin]
    refine ⟨⟨?_, (dom_H h.chord hw).1⟩, fun hw' => (dom_H h.chord hw).2 (hk hw')⟩
    rw [mem_ball_zero_iff]
    linarith [mem_closedBall_zero_iff.1 (h.sub hw)]
  refine Subset.antisymm ?_ ?_
  · refine sub_dom h.chord isPreconnected_connectedComponentIn (fun w hw => ?_) ⟨z, mem_connectedComponentIn (h1 hz), hz⟩ fun u hu w hw e => ?_
    · have := connectedComponentIn_subset _ _ hw
      rw [points_off, points_ballWin] at this; exact this.1.2
    · have := connectedComponentIn_subset _ _ hw
      rw [points_off] at this
      exact this.2 (show pt w ∈ _ from e ▸ h.arc u hu)
  · obtain ⟨w, hw, e⟩ := h.chord.2.2.2.1
    refine IsPreconnected.subset_connectedComponentIn ?_ hz h1
    rw [e]; exact isPreconnected_connectedComponentIn

theorem base_mem (hk : (c.stub r).trace ⊆ c.trace) (ht : t ∈ Ioo x y) : base (c.stub r) t ∈ points q.dom := by
  have hR := rad_pos (c.stub r) t
  have hd := rad_spec (h.not_con hk ht)
  set R := rad (c.stub r) t
  have hconv : Convex ℝ (Metric.closedBall (-(t : ℂ)) R ∩ H) := (convex_closedBall _ _).inter (convex_halfSpace_im_gt 0)
  have hcl : -(t : ℂ) ∈ closure (points q.dom) := by
    refine S12G.closure_points.2 (N6_6Region.base_closure h.chord ?_)
    rw [h.bank]; exact ⟨-t, ⟨neg_lt_neg ht.2, neg_lt_neg ht.1⟩, by simp [realPt]⟩
  obtain ⟨w, hw, hw'⟩ := Metric.mem_closure_iff.1 hcl R hR
  refine sub_dom h.chord hconv.isPreconnected inter_subset_right ⟨w, ⟨?_, (dom_H h.chord hw).1⟩, hw⟩ (fun u hu z hz e => ?_) ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_comm]; exact hw'.le
  · exact disjoint_left.1 hd (h.arc u hu) (e ▸ mem_image_of_mem _ hz.1)
  · simp [base, Metric.mem_closedBall, dist_eq_norm, R, abs_of_pos hR]
  · show 0 < (base (c.stub r) t).im
    simp [base, R, hR]

theorem lo_eq (hk : (c.stub r).trace ⊆ c.trace) (h0 : Con (c.stub r) 0) (ht : t ∈ Ioo x y) : lo (c.stub r) t = x := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := lo_spec h0 (h.nonneg.trans ht.1.le)
  refine le_antisymm (not_lt.1 fun h4 => h.not_con hk ⟨h4, h1.2.trans_lt ht.2⟩ h2) (h3 x ⟨h.nonneg, ht.1.le⟩ h.con_x)

theorem le_one (hr' : r ≤ 1) : y ≤ 1 := by linarith [h.le]

theorem hi_eq (hr' : r ≤ 1) (hk : (c.stub r).trace ⊆ c.trace) (ht : t ∈ Ioo x y) : hi (c.stub r) t = y := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hi_spec (t := t) ⟨y, ⟨ht.2.le, h.le_one hr'⟩, h.con_y⟩
  refine le_antisymm (h3 y ⟨ht.2.le, h.le_one hr'⟩ h.con_y) (not_lt.1 fun h4 => h.not_con hk ⟨ht.1.trans_le h1.1, h4⟩ h2)

theorem gap (hr' : r ≤ 1) (hk : (c.stub r).trace ⊆ c.trace) (ht : t ∈ Ioo x y) : IsGap (c.stub r) t :=
  ⟨h.not_con hk ht, y, ⟨ht.2.le, h.le_one hr'⟩, h.con_y⟩

end InStub

theorem stub_sub (hc : Good c) (hr : 0 < r) (hr' : r ≤ 1) : (c.stub r).trace ⊆ c.trace := by
  obtain ⟨T, hT, h1, -⟩ := stub_spec hc.2.1 hr hr'
  rw [h1]; exact image_mono (Icc_subset_Icc_right hT.2)

theorem con_zero (hc : Good c) (hr : 0 < r) (hr' : r ≤ 1) : Con (c.stub r) 0 := by
  obtain ⟨T, hT, h1, -⟩ := stub_spec hc.2.1 hr hr'
  show realPt (-0) ∈ _
  rw [h1]
  exact ⟨0, ⟨le_rfl, hT.1⟩, by rw [show c.run 0 = pt 0 from hc.2.1]; simp [realPt]⟩

/-- **Each gap of the stub is in the interval of a bead** whose last point is on the stub. -/
theorem exists_inStub (hc : Good c) (hr : 0 < r) (hr' : r ≤ 1) (ht : 0 < t) (hg : IsGap (c.stub r) t) :
    ∃ q x y, InStub c r q x y ∧ t ∈ Ioo x y := by
  obtain ⟨T, hT, h1, h2⟩ := stub_spec hc.2.1 hr hr'
  obtain ⟨hn, y, hy, hyc⟩ := hg
  have hyc' : realPt (-y) ∈ (c.stub r).trace := hyc
  rw [h1] at hyc'
  obtain ⟨u, hu, eu⟩ := hyc'
  have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hT.2⟩
  have ray : ∀ {a : ℝ}, 0 < a → -a ∈ Side.left.ray := fun {a} ha => by show 0 < -1 * -a; linarith
  have hy0 : 0 < y := ht.trans_le hy.1
  have habs : ∀ {a : ℝ}, 0 < a → |(-a)| = a := fun ha => by rw [abs_neg, abs_of_pos ha]
  have hyt : t ≠ y := fun e => hn (e ▸ hyc)
  have hfree : realPt (-t) ∉ c.trace := by
    rintro ⟨v, hv, ev⟩
    refine hn ?_
    show realPt (-t) ∈ _
    rw [h1]
    have := (S12G.order_contacts hc .left _ (ray ht) _ (ray hy0) v hv u hu1 ev eu).2 (by rw [habs ht, habs hy0]; exact lt_of_le_of_ne hy.1 hyt)
    exact ⟨v, ⟨hv.1, this.le.trans hu.2⟩, ev⟩
  have hG : N4_5I.Good c := ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, N6_6Rec.rec_of_simple hc.1 hc.2.1 hc.2.2.1 hc.2.2.2⟩
  obtain ⟨q, hq, hs, hb⟩ := S12G.exists_base hG (ray ht) hfree
  obtain ⟨a, ha, ea, h3⟩ := (S12G.pocket_shape hc hq).interval
  have hl : c.run q.last ∈ (c.stub r).trace := by
    rw [h1]
    refine ⟨q.last, ⟨hq.1.trans hq.2.1.le, ?_⟩, rfl⟩
    refine le_trans ?_ hu.2
    rw [hs] at h3
    simp only [Side.sign, neg_mul, one_mul] at h3
    rcases h3 with ⟨-, hB, -⟩ | ⟨-, b, hab, eb, hB, -⟩
    · exfalso
      rw [hB] at hb
      obtain ⟨z, hz, e⟩ := hb
      obtain rfl : z = -t := N4_5D.realPt_inj e
      refine disjoint_left.1 hq.2.2.2.2.2.2.1 ?_ ⟨u, hu1, eu⟩
      rw [hB]
      exact ⟨-y, by show -a < - -y; have : -a < - -t := hz; linarith [hy.1], rfl⟩
    · rw [hB] at hb
      obtain ⟨z, hz, e⟩ := hb
      obtain rfl : z = -t := N4_5D.realPt_inj e
      have hz1 : -a < - -t := hz.1
      have hz2 : - -t < -b := hz.2
      by_contra hlt
      have hb0 : 0 < -b := by linarith
      have h5 := (S12G.order_contacts hc .left _ (ray hy0) _ (ray hb0) u hu1 q.last ⟨hq.1.trans hq.2.1.le, hq.2.2.1⟩ eu
        (by rw [eb, neg_neg])).1 (not_le.1 hlt)
      rw [habs hy0, habs hb0] at h5
      refine disjoint_left.1 hq.2.2.2.2.2.2.1 ?_ ⟨u, hu1, eu⟩
      rw [hB]
      exact ⟨-y, ⟨by linarith [hy.1], by linarith⟩, rfl⟩
  obtain ⟨x', y', h⟩ := inStub hc hr hr' hq hs hl
  refine ⟨q, x', y', h, ?_⟩
  rw [h.bank] at hb
  obtain ⟨z, hz, e⟩ := hb
  obtain rfl : z = -t := N4_5D.realPt_inj e
  exact ⟨neg_lt_neg_iff.1 hz.2, neg_lt_neg_iff.1 hz.1⟩

end MoT.S15A4
