import IGBlueprint.S77Support
import IGBlueprint.Lib.Stm77_3
import IGBlueprint.Lib.N77_3FinDefs
import IGBlueprint.Lib.N77_3FinNeg
import IGBlueprint.Lib.N77_3FinTips
import IGBlueprint.Lib.N14_1Avoid
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N42_1FinOrder
import IGBlueprint.Lib.N6_3Match

/-!
# Node 77.3 is false as typed

`second_false`: the second clause fails for every `0 < q < 4` and all weights `l, r ≥ q/2 - 2`.
`n77_3_false`: so 77.3 fails as typed.

Proof. Cut the chord at its first exit from the unit disk and, seen from `∞`, at its first visit to the disk of radius
two. Both tips are inside almost surely. Fix one such pair `z` and let `M = K z` be the law of the middle. Let `f` be
the chart of the domain between the cuts with `0`, `∞` at the two tips. For every `c > 0` the image of the horn
`x > 0`, `c x < y < c x + x/(1+x)` is a domain between the same tips; with `inner = outer` equal to this domain and
the whole frontier as free flanks it is a valid ribbon, and its reference law is confined to it with probability
one. If `M` is equivalent to the reference law there, then `M` charges the confined paths. But no path is confined to
two of the horns, as two of them meet in a bounded set only. So `M` charges uncountably many disjoint events.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N77_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N15_4Fin (setStop setStop_valid)

variable {q l r : ℝ}

/-- For weights at least `q/2 - 2` the chord is simple and meets the real line only at its start. -/
theorem ae_chd (hq : q ∈ Ioo 0 4) (hl : avoid q ≤ l) (hr : avoid q ≤ r) :
    ∀ᵐ c ∂chordal q (.adjacent l r), Chd c := by
  have hk : ordinary q := ⟨hq.1, hq.2.le⟩
  have h2 : -2 < avoid q := by unfold avoid; linarith [hq.1]
  have hl' := h2.trans_le hl
  have hr' := h2.trans_le hr
  have hrd := N37_3.adjacent_ready hl' hr'
  have hleg := N7_1.legal_adj hl' hr'
  have hcum : ∀ (s : Side) (x : ℝ), 0 ≤ x → avoid q ≤ (Word.adjacent l r).cum s x := fun s x hx => by
    rw [N3_2.cum_adjacent_side _ _ _ hx]
    cases s
    · exact hl
    · exact hr
  filter_upwards [N4_5I.C3a q _ hk hrd hleg, N14_1.ae_avoid hk hrd .left (hcum .left),
    N14_1.ae_avoid hk hrd .right (hcum .right)] with c h h1 h3
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun x hx => ?_⟩
  by_contra h0
  obtain ⟨s, hs⟩ := N42_1Fin.exists_side h0
  have hm : x ∉ (Word.adjacent l r).marks := by rw [N6_3Nest.adj_marks]; exact h0
  cases s
  · exact disjoint_left.1 h1 hx ⟨hs, hm⟩
  · exact disjoint_left.1 h3 hx ⟨hs, hm⟩

/-- The two cuts of a good chord. -/
theorem twoStopped_eq {c : Curve} (h : Chd c) : c ∈ cutEvent (setStop far1) (setStop near2) ∧
    twoStopped c (setStop far1) (setStop near2) =
      (c.part 0 (c.firstTime far1), (back c (c.firstTime far1)).part 0 ((back c (c.firstTime far1)).firstTime near2)) := by
  obtain ⟨h1, h2, h3, h4⟩ := cut_times h
  set s := c.firstTime far1 with hs
  have e : (c.after ((setStop far1).cut c)).rev = back c s := by
    show (c.after (c.part 0 (c.firstTime far1))).rev = _
    rw [← hs, N10_7Fin.after_part h.simple ⟨h2.1.le, h2.2.le⟩]
    rfl
  have e2 : twoStopped c (setStop far1) (setStop near2) =
      (c.part 0 s, (back c s).part 0 ((back c s).firstTime near2)) := by
    show ((setStop far1).cut c, (setStop near2).cut ((c.after ((setStop far1).cut c)).rev)) = _
    rw [e]; rfl
  refine ⟨⟨h1, by rw [e]; exact h3, ?_, ?_⟩, e2⟩
  · rw [e2, N31_6.finish_part]; exact h.inside h2
  · rw [e2, N31_6.finish_part]
    obtain ⟨v, hv, e3⟩ := back_mid h.simple h2 h4
    rw [e3]; exact h.inside ⟨h2.1.trans hv.1, hv.2⟩

/-- **The second clause of 77.3 is false as typed**, for all weights at which the chord misses the real line. -/
theorem second_false (hq : q ∈ Ioo 0 4) (hl : avoid q ≤ l) (hr : avoid q ≤ r) : ¬ Second q l r := by
  intro H
  have hk : ordinary q := ⟨hq.1, hq.2.le⟩
  have h2 : -2 < avoid q := by unfold avoid; linarith [hq.1]
  have hp : IsProbabilityMeasure (chordal q (.adjacent l r)) :=
    N7_4Fin.prob_chordal hk (N37_3.adjacent_ready (h2.trans_le hl) (h2.trans_le hr))
  have hC := ae_chd hq hl hr
  have hR : (chordal q (.adjacent l r)).restrict (cutEvent (setStop far1) (setStop near2)) =
      chordal q (.adjacent l r) := Measure.restrict_eq_self_of_ae_mem (hC.mono fun c h => (twoStopped_eq h).1)
  have H1 := H (setStop far1) (setStop near2) (setStop_valid far1_closed) (setStop_valid near2_closed)
  rw [hR] at H1
  obtain ⟨K, ⟨hF, -, -, hK, -⟩, hB⟩ := H1
  obtain ⟨c, hc, hKc, hBc⟩ := (hC.and ((ae_of_ae_map hF hK).and (ae_of_ae_map hF hB))).exists
  obtain ⟨-, h3, -, h4⟩ := cut_times hc
  rw [(twoStopped_eq hc).2] at hKc hBc
  obtain ⟨f, U, hf, hU⟩ := tips_chart hc h3 h4
  refine no_measure hq hf _ fun B b1 b2 b3 b4 => (hBc B b1 ?_ ?_ (b4.trans hU)).2
  · rw [b2, N31_6.finish_part]
  · rw [b3, N31_6.finish_part]

/-- **Node 77.3 is false as typed.** -/
theorem n77_3_false : ¬ IGBlueprint.Lib.Stm.n77_3 := fun H => by
  have ha : avoid 2 ≤ 0 := by norm_num [avoid]
  exact second_false (q := 2) (l := 0) (r := 0) (by norm_num) ha ha
    (n77_3_iff.1 H 2 0 0 (by norm_num) (by norm_num) (by norm_num)).2.1

/-- The statement of node 77.3 as written is false. -/
theorem statement_false : ¬ type_of% @IGBlueprint.n77_3 := n77_3_false

end IGBlueprint.Lib.N77_3Fin
