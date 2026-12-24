import IGBlueprint.Lib.N14_1FinTstDefs
import IGBlueprint.Lib.N14_1Right
import IGBlueprint.Lib.N10_7FinZp
import IGBlueprint.Lib.N10_9FinCuts

/-!
# Node 14.1, uniqueness: the charts and the words of the two conditional laws

`Cfg s z Φ`: `Φ` is a chart of the region between the wall of the side `s` and the curve `z`. `cfg_right`, `cfg_left`:
the two charts of the shore laws. `sw s w f`: the word of the side `s` in the chart, with its weights and its values at
the origin.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTst

open IGBlueprint IGBlueprint.Lib.N14_1

/-- A chart of the region between the wall of the side `s` and the curve `z`. -/
structure Cfg (s : Side) (z : Curve) (Φ : SphereMap) : Prop where
  strip : ∃ U, StripChart Φ U (pt 0) pole
  up : MapsTo Φ half half
  wall : bank Φ s = s.physicalRay
  crv : bank Φ s.opp = z.openTrace
  chord : halfChord z
  simple : z.Simple
  off : Disjoint z.openTrace s.physicalRay

namespace Cfg

variable {s : Side} {z : Curve} {Φ : SphereMap}

theorem cont (h : Cfg s z Φ) : ContinuousOn Φ (closure half) := by obtain ⟨U, hU⟩ := h.strip; exact hU.1.1.2
theorem inj (h : Cfg s z Φ) : InjOn Φ (closure half) := by obtain ⟨U, hU⟩ := h.strip; exact hU.2
theorem zero (h : Cfg s z Φ) : Φ (pt 0) = pt 0 := by obtain ⟨U, hU⟩ := h.strip; exact hU.1.2.1
theorem pole (h : Cfg s z Φ) : Φ IGBlueprint.pole = IGBlueprint.pole := by
  obtain ⟨U, hU⟩ := h.strip; exact hU.1.2.2

theorem cht (h : Cfg s z Φ) : N9_3Fin.Cht Φ where
  cont := h.cont
  inj := h.inj
  up := h.up
  diff := by
    obtain ⟨U, hU⟩ := h.strip
    intro z hz
    refine (hU.1.1.1.2.2.2.2 z ⟨z, hz, rfl⟩ fun e => ?_).differentiableWithinAt
    obtain ⟨w, -, hw⟩ := h.up (show pt z ∈ half from ⟨z, hz, rfl⟩)
    rw [e] at hw
    exact OnePoint.coe_ne_infty w hw

theorem zp (h : Cfg s z Φ) : N10_7Fin.Zp Φ := h.cht.zp

theorem wall' (h : Cfg s z Φ) : Φ '' closure s.physicalRay = closure s.physicalRay := by
  have h1 := h.wall
  unfold bank at h1
  have h2 : (closure s.physicalRay : Set Sph) = insert (pt 0) (insert IGBlueprint.pole s.physicalRay) := by
    ext p; rw [N10_7Fin.closure_ray]
    constructor
    · rintro (h | h | ⟨x, hx, rfl⟩); exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr ⟨x, hx, rfl⟩)]
    · rintro (h | h | ⟨x, hx, rfl⟩); exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr ⟨x, hx, rfl⟩)]
  rw [h2, image_insert_eq, image_insert_eq, h1, h.zero, h.pole]

theorem crv' (h : Cfg s z Φ) : Φ '' closure s.opp.physicalRay = z.trace := by
  have h1 := h.crv
  unfold bank at h1
  have h2 : (closure s.opp.physicalRay : Set Sph) = insert (pt 0) (insert IGBlueprint.pole s.opp.physicalRay) := by
    ext p; rw [N10_7Fin.closure_ray]
    constructor
    · rintro (h | h | ⟨x, hx, rfl⟩); exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr ⟨x, hx, rfl⟩)]
    · rintro (h | h | ⟨x, hx, rfl⟩); exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr ⟨x, hx, rfl⟩)]
  have e : unitInterval = insert (0 : ℝ) (insert 1 (Ioo 0 1)) := by
    rw [Ioo_insert_right zero_lt_one, Ioc_insert_left zero_le_one]
  have h3 : z.trace = insert (pt 0) (insert IGBlueprint.pole z.openTrace) := by
    show z.run '' unitInterval = _
    rw [e, image_insert_eq, image_insert_eq]
    exact congrArg₂ insert h.chord.1 (congrArg₂ insert h.chord.2.1 rfl)
  rw [h2, image_insert_eq, image_insert_eq, h1, h.zero, h.pole, h3]

end Cfg

theorem real_off {z : Curve} (h1 : halfChord z) (s : Side) (h : Disjoint z.openTrace s.physicalRay) :
    Disjoint z.realTrace s.ray := by
  rw [disjoint_left]
  intro x hx hxs
  obtain ⟨t, ht, hxt⟩ := (show realPt x ∈ z.trace from hx)
  have hx0 : x ≠ 0 := by rintro rfl; exact absurd (show 0 < s.sign * 0 from hxs) (by simp)
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hx0 (Complex.ofReal_injective (OnePoint.coe_injective (hxt.symm.trans h1.1)))
  have ht1 : t ≠ 1 := by
    rintro rfl
    exact OnePoint.coe_ne_infty _ (hxt.symm.trans h1.2.1)
  exact disjoint_left.1 h ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩, hxt⟩ ⟨x, hxs, rfl⟩

theorem sub_half {p : Pocket} {c : Curve} (h : p.ofChord c) : (onSphere p.dom : Set Sph) ⊆ half := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨x, hx, e⟩ := h.2.2.2.1
  have h1 : z ∈ H \ c.finiteTrace := by
    have : points p.dom ⊆ H \ c.finiteTrace := by rw [e]; exact connectedComponentIn_subset _ _
    exact this hz
  exact ⟨z, h1.1, rfl⟩

/-- **The chart between a left curve and the right wall.** -/
theorem cfg_right {x : Curve} (h : Lft x) : Cfg .right x (betweenChart x (alongRay .right)) := by
  have hav := real_off h.chord .right h.off
  obtain ⟨U, h1, h2, h3⟩ := betweenChart_spec_right_simple h.simple h.chord.1 h.chord.2.1 h.chord.2.2 hav
  obtain ⟨p, hp, -, -, -, hU⟩ := region_eq_pocket_side_simple .right h.simple h.chord.1 h.chord.2.1 h.chord.2.2 hav h1
    h3 h2 (by obtain ⟨y, hy, h⟩ := reaches_upper_right h1 h3; exact ⟨y, show 0 < 1 * y by linarith, h⟩)
  refine ⟨⟨U, h1⟩, fun q hq => ?_, h3, h2, h.chord, h.simple, h.off⟩
  have := h1.1.1.1.2.2.1.1 hq
  rw [hU] at this
  exact sub_half hp this

/-- **The chart between the left wall and a right curve.** -/
theorem cfg_left {y : Curve} (h : Rgt y) : Cfg .left y (betweenChart (alongRay .left) y) := by
  have hav := real_off h.chord .left h.off
  have h0 := h.chord.1
  have h1 := h.chord.2.1
  obtain ⟨p, hp, hps, -⟩ := exists_side_pocket h.simple h0 h1 h.chord.2.2 .left hav
  have hb : IsBetween (alongRay .left) y (onSphere p.dom) p.chart := by
    have hfl := first_last h.simple h0 h1 hp (hps ▸ hav)
    have hsc := hp.2.2.2.2.1
    rw [hfl.1, hfl.2, show y.run 0 = pt 0 from h0, show y.run 1 = pole from h1] at hsc
    refine ⟨by rw [alongRay_start, alongRay_finish]; exact hsc, ?_, ?_, ?_, ?_⟩
    · rw [alongRay_start]; exact h0
    · rw [alongRay_finish]; exact h1
    · rw [alongRay_openTrace]
      have := base_eq' h.simple h0 h1 hav hp hps
      unfold Pocket.base at this
      rw [hps] at this
      exact this
    · have := hp.2.2.2.2.2.2.2.1
      rw [hps] at this
      simp only [Side.opp] at this
      rw [this]
      unfold Pocket.arc
      rw [hfl.1, hfl.2, N1_1.part_zero_one]
  obtain ⟨U, hU⟩ : ∃ U, IsBetween (alongRay .left) y U (betweenChart (alongRay .left) y) :=
    Classical.epsilon_spec (p := fun f => ∃ U, IsBetween (alongRay .left) y U f) ⟨p.chart, _, hb⟩
  obtain ⟨hfU, -, -, hbl, hbr⟩ := hU
  rw [alongRay_start, alongRay_finish] at hfU
  rw [alongRay_openTrace] at hbl
  obtain ⟨p, hp, -, -, -, hU⟩ := region_eq_pocket_side_simple .left h.simple h0 h1 h.chord.2.2 hav hfU
    hbl hbr (by obtain ⟨y, hy, h⟩ := reaches_upper hfU hbl; exact ⟨y, show 0 < -1 * y by linarith, h⟩)
  refine ⟨⟨U, hfU⟩, fun q hq => ?_, hbl, hbr, h.chord, h.simple, h.off⟩
  have := hfU.1.1.1.2.2.1.1 hq
  rw [hU] at this
  exact sub_half hp this

/-! ### The words -/

/-- The marks of one side read in a chart. -/
def sw (s : Side) (w : Word) (f : SphereMap) : Word :=
  s.select ⟨w.rechart f .left, []⟩ ⟨[], w.rechart f .right⟩

variable {f : SphereMap} {U : Region} {w : Word}

theorem sw_opp (s : Side) (w : Word) (f : SphereMap) (r : ℝ) : (sw s w f).cum s.opp r = 0 := by
  cases s
  · exact cum_right_nil _ _
  · exact cum_left_nil _ _

/-- The weights of the side `s`. -/
def wl (s : Side) (w : Word) : List ℝ := s.select (w.left.map Prod.snd) []
def wr (s : Side) (w : Word) : List ℝ := s.select [] (w.right.map Prod.snd)

theorem sw_weights (s : Side) (w : Word) (f : SphereMap) : (sw s w f).hasWeights (wl s w) (wr s w) := by
  cases s
  · refine ⟨?_, rfl⟩
    show (w.rechart f .left).map Prod.snd = w.left.map Prod.snd
    rw [rechart_eq, List.map_map]; rfl
  · refine ⟨rfl, ?_⟩
    show (w.rechart f .right).map Prod.snd = w.right.map Prod.snd
    rw [rechart_eq_right, List.map_map]; rfl

theorem sum_side (hw : w.legal) (s : Side) : -2 < ((w.atSide s).map Prod.snd).sum := by
  obtain ⟨r, hr, e⟩ := N6_3.exists_cum_eq_total w s
  have h1 := hw.2 s r hr
  rw [e] at h1
  have h2 : w.total s = ((w.atSide s).map Prod.snd).sum := by
    show ∑ i : Fin (w.atSide s).length, ((w.atSide s).get i).2 = _
    rw [← List.sum_ofFn]
    congr 1
    refine List.ext_getElem (by simp) fun n h1 h2 => by simp
  rwa [h2] at h1

theorem wl_sum (hw : w.legal) (s : Side) : -2 < (wl s w).sum := by
  cases s
  · exact sum_side hw .left
  · show (-2 : ℝ) < ([] : List ℝ).sum; norm_num

theorem wr_sum (hw : w.legal) (s : Side) : -2 < (wr s w).sum := by
  cases s
  · show (-2 : ℝ) < ([] : List ℝ).sum; norm_num
  · exact sum_side hw .right

/-- **The word is legal and reads the weight of `w` at the origin.** -/
theorem sw_spec {s : Side} (hf : StripChart f U (pt 0) pole) (hb : bank f s = s.physicalRay) (hw : w.legal) :
    (sw s w f).legal ∧ (sw s w f).cum s 0 = w.cum s 0 := by
  cases s
  · have h0 : (sw .left w f).cum .left 0 = w.cum .left 0 := by
      show (⟨w.rechart f .left, []⟩ : Word).cum .left 0 = _
      rw [cum_list', cum_list']
      show ((w.rechart f .left).map _).sum = (w.left.map _).sum
      rw [rechart_eq, List.map_map]
      congr 1
      refine List.map_congr_left fun m hm => if_congr ?_ rfl rfl
      show |pm f m.1| ≤ 0 ↔ |m.1| ≤ 0
      rw [abs_nonpos_iff, abs_nonpos_iff]
      constructor
      · intro h
        by_contra h1
        have h2 := preMark_spec hf hb (lt_of_le_of_ne (left_nonpos hw.1 hm) h1)
        unfold pm at h
        rw [ite_eq_right h1] at h
        exact absurd h2.1 (by rw [h]; exact lt_irrefl _)
      · intro h; rw [h]; simp [pm]
    refine ⟨⟨ordered_rechart hf hb hw.1, fun σ r hr => ?_⟩, h0⟩
    cases σ
    · rcases hr.eq_or_lt with rfl | hr
      · rw [h0]; exact hw.2 _ 0 le_rfl
      · show -2 < (⟨w.rechart f .left, []⟩ : Word).cum .left r
        rw [cum_rechart_left hf hb hw.1 hr]; exact hw.2 _ _ (abs_nonneg _)
    · rw [show (sw .left w f).cum .right r = 0 from sw_opp .left w f r]; norm_num
  · have h0 : (sw .right w f).cum .right 0 = w.cum .right 0 := by
      show (⟨[], w.rechart f .right⟩ : Word).cum .right 0 = _
      rw [cum_list', cum_list']
      show ((w.rechart f .right).map _).sum = (w.right.map _).sum
      rw [rechart_eq_right, List.map_map]
      congr 1
      refine List.map_congr_left fun m hm => if_congr ?_ rfl rfl
      show |pmR f m.1| ≤ 0 ↔ |m.1| ≤ 0
      rw [abs_nonpos_iff, abs_nonpos_iff]
      constructor
      · intro h
        by_contra h1
        have h2 := preMarkR_spec hf hb (lt_of_le_of_ne (right_nonneg hw.1 hm) (Ne.symm h1))
        unfold pmR at h
        rw [ite_eq_right h1] at h
        exact absurd h2.1 (by rw [h]; exact lt_irrefl _)
      · intro h; rw [h]; exact pmR_zero f
    refine ⟨⟨ordered_rechart_right hf hb hw.1, fun σ r hr => ?_⟩, h0⟩
    cases σ
    · rw [show (sw .right w f).cum .left r = 0 from sw_opp .right w f r]; norm_num
    · rcases hr.eq_or_lt with rfl | hr
      · rw [h0]; exact hw.2 _ 0 le_rfl
      · show -2 < (⟨[], w.rechart f .right⟩ : Word).cum .right r
        rw [cum_rechart_right hf hb hw.1 hr]; exact hw.2 _ _ (abs_nonneg _)

theorem lawR_eq (k : ℝ) (w : Word) (x : Curve) : lawR k w x =
    inChart (betweenChart x (alongRay .right)) (chordal k (sw .right w (betweenChart x (alongRay .right)))) := rfl

theorem lawL_eq (k : ℝ) (w : Word) (y : Curve) : lawL k w y =
    inChart (betweenChart (alongRay .left) y) (chordal k (sw .left w (betweenChart (alongRay .left) y))) := rfl

end IGBlueprint.Lib.N14_1FinTst
