import IGBlueprint.Lib.N14_1PocketGFF
import IGBlueprint.Lib.N14_1Right

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

/-- The actual full right pocket chart has a legal pulled-back outside word,
with a zero left reading and every right force located in that chart. -/
theorem right_pocket_word {w : Word} (hw : w.legal) {c : Curve} (hc : N4_5I.Good c)
    (hav : Disjoint c.realTrace Side.right.ray) {p : Pocket} (hp : p.ofChord c)
    (hs : p.side = .right) :
    let v : Word := ⟨[],w.rechart p.chart .right⟩
    v.legal ∧ p.readsWord w v 0 := by
  intro v
  have hfl := first_last hc.1 hc.2.1 hc.2.2.1 hp (hs ▸ hav)
  have hstrip := hp.2.2.2.2.1
  rw [hfl.1,hfl.2,hc.2.1,hc.2.2.1] at hstrip
  have hbase := base_eq hc hav hp hs
  unfold Pocket.base at hbase
  rw [hs] at hbase
  have hvo : v.ordered := ordered_rechart_right hstrip hbase hw.1
  have hL (r : ℝ) : v.cum .left r = 0 := cum_left_nil _ r
  have hR {r : ℝ} (hr : 0 < r) :
      v.cum .right r = w.cum .right |p.atReal r| :=
    cum_rechart_right hstrip hbase hw.1 hr
  have hpos (r : ℝ) (hr : 0 < r) : -2 < v.cum .right r :=
    by rw [hR hr]; exact hw.2 .right _ (abs_nonneg _)
  have hzero : -2 < v.cum .right 0 := by
    obtain ⟨r,he,hr⟩ := ((eventually_cum_zero v .right).and self_mem_nhdsWithin).exists
    rw [← he]
    exact hpos r hr
  refine ⟨⟨hvo,fun s r hr => ?_⟩,hvo,?_,?_⟩
  · cases s
    · rw [hL]
      norm_num
    · rcases hr.lt_or_eq with h | rfl
      · exact hpos r h
      · exact hzero
  · intro r hr
    rw [hs]
    exact hL r
  · intro x hx
    rw [hs] at hx ⊢
    have hx' : 0 < x := by change 0 < 1*x at hx; linarith
    rw [abs_of_pos hx',Pocket.read,hs]
    exact hR hx'

/-- The left analogue uses the actual left pocket chart, including all
nonzero force positions before drawing the path in that chart. -/
theorem left_pocket_word {w : Word} (hw : w.legal) {c : Curve} (hc : N4_5I.Good c)
    (hav : Disjoint c.realTrace Side.left.ray) {p : Pocket} (hp : p.ofChord c)
    (hs : p.side = .left) :
    let v : Word := ⟨w.rechart p.chart .left,[]⟩
    v.legal ∧ p.readsWord w v 0 := by
  intro v
  have hfl := first_last hc.1 hc.2.1 hc.2.2.1 hp (hs ▸ hav)
  have hstrip := hp.2.2.2.2.1
  rw [hfl.1,hfl.2,hc.2.1,hc.2.2.1] at hstrip
  have hbase := base_eq hc hav hp hs
  unfold Pocket.base at hbase
  rw [hs] at hbase
  have hvo : v.ordered := ordered_rechart hstrip hbase hw.1
  have hR (r : ℝ) : v.cum .right r = 0 := cum_right_nil _ r
  have hL {r : ℝ} (hr : 0 < r) :
      v.cum .left r = w.cum .left |p.atReal (-r)| :=
    cum_rechart_left hstrip hbase hw.1 hr
  have hpos (r : ℝ) (hr : 0 < r) : -2 < v.cum .left r :=
    by rw [hL hr]; exact hw.2 .left _ (abs_nonneg _)
  have hzero : -2 < v.cum .left 0 := by
    obtain ⟨r,he,hr⟩ := ((eventually_cum_zero v .left).and self_mem_nhdsWithin).exists
    rw [← he]
    exact hpos r hr
  refine ⟨⟨hvo,fun s r hr => ?_⟩,hvo,?_,?_⟩
  · cases s
    · rcases hr.lt_or_eq with h | rfl
      · exact hpos r h
      · exact hzero
    · rw [hR]
      norm_num
  · intro r hr
    rw [hs]
    exact hR r
  · intro x hx
    rw [hs] at hx ⊢
    have hx' : x < 0 := by change 0 < -1*x at hx; linarith
    rw [abs_of_neg hx',Pocket.read,hs]
    simpa only [neg_neg] using hL (neg_pos.2 hx')

end IGBlueprint.Lib.N14_1
