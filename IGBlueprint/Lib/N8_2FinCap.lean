import IGBlueprint.Lib.N8_4FinTwo
import IGBlueprint.Lib.N8_4FinStep
import IGBlueprint.Lib.N8_2FinExt
import IGBlueprint.Lib.N10_1MarkedTail

/-!
# Node 8.2: pieces along negative totals, and remote balls

`die_left`: a piece of a word whose left total is below `-2` dies. `cap_zero`: the chords of legal words
rarely come near a remote point at which the partial sums are above `-2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Fit Facts)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ} {w : Word}

theorem total_site (hk : ordinary k) (hw : w.ready) (ht : w.total .right < -2) :
    ∃ x : ℝ, 0 < x ∧ IsGreatest (w.sites .right) x ∧ ∀ r, x ≤ r → w.cum .right r = w.total .right := by
  have h0 := cum_of_ready hw .right
  have hfin : (w.sites .right).Finite := by
    refine (List.finite_toSet ((w.atSide .right).map Prod.fst)).subset fun x hx => ?_
    obtain ⟨b, hb⟩ := hx
    exact List.mem_map.2 ⟨_, hb, rfl⟩
  have hne : (w.sites .right).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have h1 : w.atSide .right = [] := List.eq_nil_iff_forall_not_mem.2 fun m hm =>
      (h ▸ (⟨m.2, hm⟩ : m.1 ∈ w.sites .right) : m.1 ∈ (∅ : Set ℝ))
    rw [N8_3Fin.total_eq_sum, h1] at ht
    norm_num at ht
  obtain ⟨x, hx, hmax⟩ := hfin.isCompact.exists_isGreatest hne
  have hc : ∀ r, x ≤ r → w.cum .right r = w.total .right := fun r hr => by
    rw [N14_1.cum_list', N8_3Fin.total_eq_sum]
    congr 1
    refine List.map_congr_left fun m hm => ite_eq_left ?_
    have h1 : 0 ≤ m.1 := N14_1.right_nonneg hw.1 (m := m) hm
    rw [abs_of_nonneg h1]
    exact (hmax ⟨m.2, hm⟩).trans hr
  refine ⟨x, ?_, ⟨hx, hmax⟩, hc⟩
  obtain ⟨b, hb⟩ := hx
  refine lt_of_le_of_ne (N14_1.right_nonneg hw.1 (m := (x, b)) hb) fun e => ?_
  rw [hc 0 (by rw [← e])] at h0
  linarith

theorem die_right (hk : ordinary k) (hw : w.ready) (ht : w.total .right < -2) (hl : -2 < w.total .left) :
    ∀ᵐ a ∂stageLaw k w, a.life ≠ ⊤ := by
  obtain ⟨x, hx0, hx, hc⟩ := total_site hk hw ht
  have hr : w.total .right < avoid k := by unfold avoid; linarith [hk.1]
  have h26 := IGBlueprint.n2_6 k w hk.1 hw hr hl x hx
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hSC⟩, hfg⟩, -, -⟩ : IsCoupledLaw k w (coupled k w) :=
    Classical.epsilon_spec (n2_3.1 k hk.1 w hw.1).1.exists
  have hR : Runs k w e.law X := ⟨hXm, ⟨F, B, hSC.1, hSC.2.1.1⟩, hfg⟩
  have hlaw : e.law.map X = stageLaw k w :=
    (N2_3.isStageLaw_unique hk.1 hw.1 (N2_6.isStageLaw_stageLaw hk.1 hw.1)
      ⟨e, X, hR, hXm.aemeasurable, rfl⟩).symm
  have h28 := IGBlueprint.n2_8 k w hk hw
  rw [← hlaw] at h28 h26
  rw [← hlaw]
  have hm : MeasurableSet {a : Stage | a.life ≠ ⊤} :=
    (N2_5.measurable_stage_obs.2.2 (measurableSet_singleton ⊤)).compl
  rw [ae_map_iff hXm.aemeasurable hm]
  filter_upwards [ae_of_ae_map hXm.aemeasurable h28, ae_of_ae_map hXm.aemeasurable h26,
    hSC.2.1.1.2.2.2.2, hfg] with ω h1 h2 hp hg
  rcases h2 with h2 | ⟨t, ht'⟩ | h2
  · exact absurd h2 hx0.ne'
  · intro hl
    have h4 := h1.2.2 .right x (by simpa [Side.ray, Side.sign] using hx0) t ht'
    have h5 := N5_2Fin.legal_record hw.1 hg.2 hp (by rw [hl]; exact ENNReal.coe_lt_top) h4.1
    rw [abs_of_pos hx0] at h4
    rw [hc _ h4.2] at h5
    linarith
  · exact h2.1.ne

theorem finish_ne {a : Stage} (hg : a.generated) (hl : a.life ≠ ⊤) : a.path.finish ≠ pole := by
  have h1 := N4_3Rep.finish_ofRaw (N1_1.rawOf (N4_3Start.fromTime_continuousOn hg))
  rw [← N1_1.ofFun_eq_rawOf] at h1
  have h2 : a.path.finish = a.fromTime 1 := h1
  rw [h2]
  unfold Stage.fromTime Stage.endPoint
  rw [ite_eq_right (lt_irrefl _), ite_eq_right hl]
  exact OnePoint.coe_ne_infty _

theorem total_swap (w : Word) : w.swap.total .right = w.total .left ∧ w.swap.total .left = w.total .right := by
  exact ⟨N8_4Fin.total_swap w .right, N8_4Fin.total_swap w .left⟩

/-- **A piece along a wall with a low total dies.** -/
theorem die_left (hk : ordinary k) (hw : w.ready) (ht : w.total .left < -2) (hr : -2 < w.total .right) :
    ∀ᵐ c ∂chordal k w, c.finish ≠ pole := by
  have key : ∀ {v : Word}, v.ready → v.total .right < -2 → -2 < v.total .left →
      ∀ᵐ c ∂chordal k v, c.finish ≠ pole := by
    intro v hv h1 h2
    obtain ⟨g1, g2, g3, -⟩ := rdr_spec hk hv
    have h3 := die_right hk hv h1 h2
    rw [← g2] at h3
    filter_upwards [g3, ae_of_ae_map g1.aemeasurable h3] with c h4 h5
    rw [← h4.1]
    exact finish_ne h4.2.gen h5
  have hs : w.swap.ready := N5_4.swap_ready _ hw
  obtain ⟨e1, e2⟩ := total_swap w
  have h1 := key hs (by rw [e1]; exact ht) (by rw [e2]; exact hr)
  rw [N15_3.chordal_swap hk.1 hw.1] at h1
  have h2 := ae_of_ae_map (N8_4Fin.mirE.measurable.aemeasurable) h1
  filter_upwards [h2] with c hc h
  refine hc ?_
  have h1 : (N8_4Fin.mir c).finish = mirror c.finish := N15_3.finish_cmap c
  refine h1.trans ?_
  rw [h]
  rfl

/-- **Remote points are rarely approached.** -/
theorem cap_zero (hk : ordinary k) {W : ℕ → Word} (hr : ∀ j, (W j).ready) {B : ℝ}
    (hL : ∀ j z, 0 ≤ z → (W j).cum .left z ≤ B) (hR : ∀ j z, 0 ≤ z → avoid k ≤ (W j).cum .right z)
    {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) (m : ℝ) :
    Tendsto (fun j => chordal k (W j) {c | ∃ z ∈ c.finiteTrace, ‖z - (x j : ℂ)‖ ≤ m}) atTop (𝓝 0) := by
  have hav : -2 < avoid k := by unfold avoid; linarith [hk.1]
  obtain ⟨a, C, ha, hC, hcap⟩ := N10_1.cap_estimate k (max 0 B) (avoid k) (avoid k) hk (le_max_left _ _) hav
  set h : ℕ → ℝ := fun j => (|m| + 1) / x j with hh
  have hh0 : Tendsto h atTop (𝓝 0) := hx.const_div_atTop _
  have hlim : Tendsto (fun j => ENNReal.ofReal (C * h j ^ a)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => C * h j ^ a) atTop (𝓝 (C * 0 ^ a)) :=
      (hh0.rpow_const (Or.inr ha.le)).const_mul C
    rw [Real.zero_rpow ha.ne', mul_zero] at h1
    have := (ENNReal.continuous_ofReal.tendsto 0).comp h1
    rwa [ENNReal.ofReal_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (.of_forall fun j => zero_le) ?_
  filter_upwards [hx.eventually_gt_atTop 0, hh0.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num))]
    with j h1 h2
  have h3 : 0 < h j := by simp only [hh]; positivity
  have h4 := hcap (W j) (hr j) (fun z hz => (hL j z hz).trans (le_max_right _ _)) (x j) h1
    (fun z hz => hR j z hz.1) (fun z hz => hR j z (by linarith)) (h j) ⟨h3, h2⟩
  have : IsProbabilityMeasure (chordal k (W j)) := StageLaw.isProbabilityMeasure_chordal hk.1 (hr j).1
  refine (measure_mono (t := N9_2.approaches (x j) (h j)) ?_).trans ?_
  · rintro c ⟨z, hz, hzm⟩
    refine ⟨z, hz, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, abs_of_pos h1]
    simp only [hh]
    rw [div_mul_cancel₀ _ h1.ne']
    linarith [le_abs_self m]
  · rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal h4

end IGBlueprint.Lib.N8_2Fin
