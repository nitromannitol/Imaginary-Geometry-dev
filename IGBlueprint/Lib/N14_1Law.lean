import IGBlueprint.Lib.N14_1Between
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.N15_6Q

/-!
# Node 14.1: the conditional law of the left path given the right path

* `phiL f t = Re (localCoord f t)`, the chart along the left ray; `preMark_spec`, `phiL_neg`.
* `pm f y`: a left mark position transported back by the chart; `abs_pm_le`, `pm_mono`.
* `ordered_rechart`, `cum_rechart_left`: the recharted left word is ordered, and reads
  `w.cum .left |phiL f (-t)|` at radius `t > 0`.
* `cum_wdil_div`, `eventually_cum_zero`.
* **`holder_eq_shoreLaw`**: for a good chord `R` missing the open left ray, every law `Q` with
  `HolderLaw k (w.more 0 2) .left 0 R Q` equals `shoreLaw k w (alongRay .left) R true false`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_1

open IGBlueprint

/-- The chart along the real line. -/
def phiL (f : SphereMap) (t : ℝ) : ℝ := (localCoord f t).re

/-- A left mark position transported back by the chart. -/
def pm (f : SphereMap) (y : ℝ) : ℝ := if y = 0 then 0 else preMark f .left (realPt y)

theorem pm_zero (f : SphereMap) : pm f 0 = 0 := by simp [pm]

section Chart

variable {f : SphereMap} {U : Region} (hf : StripChart f U (pt 0) pole)
  (hbl : bank f .left = Side.left.physicalRay)

include hf hbl in
theorem phiL_neg {t : ℝ} (ht : t < 0) : phiL f t < 0 := by
  obtain ⟨s, hs, h1, -⟩ := localCoord_left hf hbl ht
  simp only [phiL, h1, Complex.ofReal_re]
  exact hs

include hf hbl in
theorem preMark_spec {y : ℝ} (hy : y < 0) :
    preMark f .left (realPt y) < 0 ∧ phiL f (preMark f .left (realPt y)) = y := by
  have hex : ∃ x, x ∈ Side.left.ray ∧ f (realPt x) = realPt y := by
    have : realPt y ∈ bank f .left := by
      rw [hbl]; exact ⟨y, show 0 < -1 * y by linarith, rfl⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := this
    exact ⟨x, hx, he⟩
  have h := Classical.epsilon_spec hex
  change preMark f .left (realPt y) ∈ Side.left.ray ∧
    f (realPt (preMark f .left (realPt y))) = realPt y at h
  obtain ⟨hx, he⟩ := h
  have hx' : preMark f .left (realPt y) < 0 := by
    have : 0 < -1 * preMark f .left (realPt y) := hx
    linarith
  obtain ⟨s, -, hs, he'⟩ := localCoord_left hf hbl hx'
  have hsy : s = y := Complex.ofReal_injective (OnePoint.coe_injective (he'.symm.trans he))
  exact ⟨hx', by simp only [phiL, hs, Complex.ofReal_re, hsy]⟩

include hf hbl in
theorem phiL_le_iff {x y : ℝ} (hx : x < 0) (hy : y < 0) : phiL f x ≤ phiL f y ↔ x ≤ y :=
  (left_strictMono_Iio hf hbl).le_iff_le hx hy

include hf hbl in
theorem abs_pm_le {y t : ℝ} (hy : y ≤ 0) (ht : 0 < t) :
    |pm f y| ≤ t ↔ |y| ≤ |phiL f (-t)| := by
  unfold pm
  split_ifs with h0
  · subst h0; simp [ht.le]
  · have hy' : y < 0 := lt_of_le_of_ne hy h0
    obtain ⟨hx, hφ⟩ := preMark_spec hf hbl hy'
    have hneg := phiL_neg hf hbl (show -t < 0 by linarith)
    have hmt : -t < 0 := by linarith
    rw [abs_of_neg hx, abs_of_neg hy', abs_of_neg hneg]
    have key := phiL_le_iff hf hbl hmt hx
    rw [hφ] at key
    constructor
    · intro h; have := key.2 (by linarith); linarith
    · intro h; have := key.1 (by linarith); linarith

include hf hbl in
theorem pm_mono {y y' : ℝ} (hy' : y' ≤ 0) (h : y ≤ y') : pm f y ≤ pm f y' := by
  have hy : y ≤ 0 := h.trans hy'
  by_cases h0' : y' = 0
  · rw [h0', pm_zero]
    by_cases h0 : y = 0
    · rw [h0, pm_zero]
    · unfold pm; rw [if_neg h0]
      exact (preMark_spec hf hbl (lt_of_le_of_ne hy h0)).1.le
  have h0 : y ≠ 0 := fun h0 => h0' (le_antisymm hy' (h0 ▸ h))
  unfold pm
  rw [if_neg h0, if_neg h0']
  · obtain ⟨hx, hφ⟩ := preMark_spec hf hbl (lt_of_le_of_ne hy h0)
    obtain ⟨hx', hφ'⟩ := preMark_spec hf hbl (lt_of_le_of_ne hy' h0')
    exact (phiL_le_iff hf hbl hx hx').1 (by rw [hφ, hφ']; exact h)

theorem rechart_eq (w : Word) : w.rechart f .left = w.left.map fun m => (pm f m.1, m.2) := rfl

include hf hbl in
theorem ordered_rechart {w : Word} (hw : w.ordered) :
    (⟨w.rechart f .left, []⟩ : Word).ordered := by
  have hlen : (w.rechart f .left).length = w.left.length := by simp [rechart_eq]
  have hget : ∀ i : Fin (w.rechart f .left).length,
      ((w.rechart f .left).get i).1 = pm f (w.xL (Fin.cast hlen i)) := by
    intro i
    show ((w.rechart f .left)[(i : ℕ)]).1 = pm f (w.left[(i : ℕ)]'(hlen ▸ i.2)).1
    simp [Word.rechart, Word.atSide, Side.select, pm]
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i => i.elim0, fun i => i.elim0⟩
  · show ((w.rechart f .left).get j).1 ≤ ((w.rechart f .left).get i).1
    rw [hget, hget]
    exact pm_mono hf hbl (hw.2.1 _) (hw.1 (show Fin.cast hlen i ≤ Fin.cast hlen j from hij))
  · show ((w.rechart f .left).get i).1 ≤ 0
    rw [hget, ← pm_zero f]
    exact pm_mono hf hbl le_rfl (hw.2.1 _)

include hf hbl in
theorem cum_rechart_left {w : Word} (hw : w.ordered) {t : ℝ} (ht : 0 < t) :
    (⟨w.rechart f .left, []⟩ : Word).cum .left t = w.cum .left |phiL f (-t)| := by
  rw [cum_list', cum_list']
  show ((w.rechart f .left).map _).sum = (w.left.map _).sum
  rw [rechart_eq, List.map_map]
  congr 1
  refine List.map_congr_left fun m hm => ?_
  exact if_congr (abs_pm_le hf hbl (left_nonpos hw hm) ht) rfl rfl

end Chart

theorem cum_right_nil (l : Marks) (r : ℝ) : (⟨l, []⟩ : Word).cum .right r = 0 := by
  rw [cum_list']; rfl

theorem cum_wdil_div {a : ℝ} (ha : 0 < a) (w : Word) (s : Side) (r : ℝ) :
    (N61_1.wdil a w).cum s r = w.cum s (r / a) := by
  have e : (N61_1.wdil a w).atSide s = (w.atSide s).map fun p => (a * p.1, p.2) := by
    cases s <;> rfl
  rw [cum_list', cum_list', e, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => if_congr ?_ rfl rfl
  rw [abs_mul, abs_of_pos ha, le_div_iff₀ ha, mul_comm]

theorem eventually_cum_zero (w : Word) (s : Side) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), w.cum s r = w.cum s 0 := by
  have hfin : ((w.atSide s).toFinset : Set (ℝ × ℝ)).Finite := Finset.finite_toSet _
  have hall : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ m ∈ ((w.atSide s).toFinset : Set (ℝ × ℝ)),
      (|m.1| ≤ r ↔ |m.1| ≤ 0) := by
    refine (Filter.eventually_all_finite hfin).2 fun m _ => ?_
    rcases (abs_nonneg m.1).lt_or_eq with h | h
    · filter_upwards [Ioo_mem_nhdsGT h] with r hr
      exact ⟨fun h' => absurd h' (not_le.2 hr.2), fun h' => absurd h' (not_le.2 h)⟩
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have : (0 : ℝ) < r := hr
      rw [← h]
      exact ⟨fun _ => le_rfl, fun _ => this.le⟩
  filter_upwards [hall] with r hr
  rw [cum_list', cum_list']
  congr 1
  refine List.map_congr_left fun m hm => if_congr (hr m (List.mem_toFinset.2 hm)) rfl rfl

/-- Equal cumulatives at every positive radius give equal cumulatives at `0`. -/
theorem cum_zero_of_pos {w v : Word} {s : Side} (h : ∀ r, 0 < r → w.cum s r = v.cum s r) :
    w.cum s 0 = v.cum s 0 := by
  obtain ⟨r, h1, h2, hr⟩ := ((eventually_cum_zero w s).and ((eventually_cum_zero v s).and
    self_mem_nhdsWithin)).exists
  rw [← h1, ← h2, h r hr]

/-! ### The kernel of the left path -/

/-- The chart between the left ray and a good chord missing it is a strip chart with the left ray
as its left bank. -/
theorem betweenChart_strip {c : Curve} (hc : N4_5I.Good c) (hav : Disjoint c.realTrace Side.left.ray) :
    ∃ U, StripChart (betweenChart (alongRay .left) c) U (pt 0) pole ∧
      bank (betweenChart (alongRay .left) c) .left = Side.left.physicalRay := by
  obtain ⟨p, hp, hps, -⟩ := exists_side_pocket hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 .left hav
  have hex : ∃ f, ∃ U, IsBetween (alongRay .left) c U f :=
    ⟨p.chart, _, isBetween_pocket hc hav hp hps⟩
  obtain ⟨U, hU⟩ : ∃ U, IsBetween (alongRay .left) c U (betweenChart (alongRay .left) c) :=
    Classical.epsilon_spec hex
  obtain ⟨hfU, -, -, hbl, -⟩ := hU
  rw [alongRay_start, alongRay_finish] at hfU
  rw [alongRay_openTrace] at hbl
  exact ⟨U, hfU, hbl⟩

/-- **The resampling law of the left path is the shore law.** For a good chord `R` missing the
open left ray, a law `Q` with `HolderLaw k (w.more 0 2) .left 0 R Q` is the law of the left
shore chord between the left ray and `R`. -/
theorem holder_eq_shoreLaw {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {R : Curve}
    (hR : N4_5I.Good R) (hav : Disjoint R.realTrace Side.left.ray) {Q : Measure Curve}
    (hQ : HolderLaw k (w.more 0 2) .left 0 R Q) :
    Q = shoreLaw k w (alongRay .left) R true false := by
  obtain ⟨q, hq, hqs, hq0, hq1, a, ha, heq⟩ := betweenChart_left hR hav
  obtain ⟨U, hgU, hgl⟩ := betweenChart_strip hR hav
  set g := betweenChart (alongRay .left) R with hg
  obtain ⟨v, hv, hlaw⟩ := hQ.2.2.1 q hq hqs
  have hqc : ContinuousOn q.chart (closure half) := hq.2.2.2.2.1.1.1.2
  -- the law through the pocket chart
  have hA : Q = inChart q.chart (chordal k v) := by
    have hae : (fun y => (q.branch y).map q.chart) =ᵐ[Q] id := by
      filter_upwards [hQ.2.1] with y hy
      obtain ⟨⟨hy0, hy1, -⟩, hys, -, hfol, -⟩ := hy
      exact map_branch hq ⟨hq0, hq1⟩ hR.2.1 hR.2.2.1 hys hy0 hy1 (hfol q hq hqs)
    have h1 : Q.map (fun y => (q.branch y).map q.chart) = Q := by
      rw [Measure.map_congr hae, Measure.map_id]
    rw [← h1, inChart, ← hlaw.2]
    exact (AEMeasurable.map_map_of_aemeasurable
      (by rw [hlaw.2]; exact aemeasurable_map_chordal hk hv.1 hqc) hlaw.1).symm
  -- the shore law through the dilated recharted word
  have hW' := ordered_rechart hgU hgl hw
  set W' : Word := ⟨w.rechart g .left, []⟩ with hW'def
  have hdc := N17_2Rev.continuous_dilation ha
  have hB : shoreLaw k w (alongRay .left) R true false =
      inChart q.chart (chordal k (N61_1.wdil a W')) := by
    show inChart g (chordal k W') = _
    rw [N61_1.chordal_wdil' hk hW' ha, inChart, inChart,
      AEMeasurable.map_map_of_aemeasurable ?_
        (N17_2Chart.continuous_mapCurve hdc).measurable.aemeasurable]
    · refine Measure.map_congr ?_
      filter_upwards [N3_2.ae_trace hk hW'] with c hc
      show c.map g = (c.map (dilation a)).map q.chart
      rw [N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hc
        hdc.continuousOn (N15_6P.dil_closure ha) hqc]
      exact N17_2Chart.map_congr hc heq
    · rw [← N61_1.chordal_wdil' hk hW' ha]
      exact aemeasurable_map_chordal hk (N61_1.ordered_wdil ha hW') hqc
  -- the two words have the same cumulatives
  have hat : ∀ x : ℝ, q.atReal x = phiL g (x / a) := by
    intro x
    have e : g (realPt (x / a)) = q.chart (realPt x) := by
      rw [heq (N9_8.realPt_mem_closure_half _)]
      show q.chart (dilation a (realPt (x / a))) = _
      rw [N61_1.dilation_realPt]
      congr 2
      field_simp
    show (value (q.chart (realPt x))).re = (value (g (pt ((x / a : ℝ) : ℂ)))).re
    rw [← e]
    rfl
  have hpos : ∀ r, 0 < r → (N61_1.wdil a W').cum .left r = v.cum .left r := by
    intro r hr
    rw [cum_wdil_div ha, cum_rechart_left hgU hgl hw (div_pos hr ha)]
    have h3 := hv.2.2 (-r) (show -r ∈ q.side.ray by rw [hqs]; show 0 < -1 * -r; linarith)
    rw [hqs, abs_neg, abs_of_pos hr] at h3
    rw [h3, Pocket.read, hqs, cum_more' _ _ _ _ (abs_nonneg _), hat]
    simp [Side.select, neg_div]
  have hcum : ∀ s r, 0 ≤ r → (N61_1.wdil a W').cum s r = v.cum s r := by
    intro s r hr
    cases s
    · rcases hr.lt_or_eq with hr | rfl
      · exact hpos r hr
      · exact cum_zero_of_pos hpos
    · rw [cum_wdil_div ha, cum_right_nil]
      have := hv.2.1 r hr
      rw [hqs] at this
      exact this.symm
  rw [hA, hB, chordal_eq_of_cum hk (N61_1.ordered_wdil ha hW') hv.1 hcum]

end IGBlueprint.Lib.N14_1
