import IGBlueprint.Lib.N20_1ArcEvent

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

/-! # Node 56.7: a start event at a small time

The start event of node 20.1, at a time at most `1/20` and with driver displacement at most `1/2`. -/

namespace IGBlueprint.Lib.N56_7Fin

open IGBlueprint IGBlueprint.Lib N20_1 N20_1X N20_1Z

/-- The driver has moved at most `1/2` up to time `s`. -/
def smallEvent (s : ℝ≥0) : Set Hist := {h | ∀ t ∈ segmentSamples s, |h.1 t - h.1 0| ≤ 1 / 2}

theorem measurableSet_smallEvent (s : ℝ≥0) : MeasurableSet (smallEvent s) := by
  have hW (s : ℝ≥0) : Measurable fun h : Hist => h.1 s := (measurable_pi_apply s).comp measurable_fst
  have : smallEvent s = ⋂ t ∈ segmentSamples s, {h | |h.1 t - h.1 0| ≤ 1 / 2} := by
    ext h; simp [smallEvent]
  rw [this]
  exact MeasurableSet.biInter (segmentSamples_countable s) fun t _ =>
    measurableSet_le ((hW t).sub (hW 0)).abs measurable_const

theorem smallEvent_iff {r : Radial} (hW : Continuous r.W) {s : ℝ≥0} :
    r.past s ∈ smallEvent s ↔ ∀ t ≤ s, |r.W t - r.W 0| ≤ 1 / 2 := by
  constructor
  · intro h
    let K : Set ℝ≥0 := {t | |r.W t - r.W 0| ≤ 1 / 2}
    have hK : IsClosed K := isClosed_le (hW.sub continuous_const).abs continuous_const
    have hsub : segmentSamples s ⊆ K := by
      intro t ht
      simpa only [K, mem_ofPred_eq, Radial.past, min_eq_right (mem_Iic.1 (segmentSamples_subset s ht)),
        min_eq_right (show (0 : ℝ≥0) ≤ s from bot_le)] using h t ht
    exact fun t ht => (Iic_subset_closure_segmentSamples s).trans (closure_minimal hsub hK) ht
  · intro h t ht
    have ht' := mem_Iic.1 (segmentSamples_subset s ht)
    simpa only [Radial.past, min_eq_right ht', min_eq_right (show (0 : ℝ≥0) ≤ s from bot_le)] using h t ht'

/-- Interior tip and interior gap at arbitrarily small rational times. -/
theorem exists_small_interior {r : Radial} (hW : Continuous r.W) (hv : r.valid) (hl : r.life = ⊤)
    (hc : Continuous r.oneGap) (hocc : ∀ t, noCollisionTime r.oneGap t) {b : ℝ≥0} (hb : 0 < b) :
    ∃ p : ℚ, 0 < p ∧ (p : ℝ) < b ∧ r.tip (p : ℝ).toNNReal ∈ D ∧
      r.oneGap (p : ℝ).toNNReal ∈ Ioo 0 (2 * π) := by
  have htc : Continuous r.tip := by
    have ht := hv.1
    rw [hl] at ht
    have hus : {t : ℝ≥0 | (t : ℝ≥0∞) < ⊤} = univ := by ext v; simp
    rwa [hus, continuousOn_univ] at ht
  obtain ⟨s, hs, htip⟩ := exists_interior_tip hW (half_pos hb)
    (hv.2 _ (by rw [hl]; exact ENNReal.coe_lt_top))
  let E : Set ℝ := (fun t : ℝ => r.tip t.toNNReal) ⁻¹' D
  let O := Ioo (0 : ℝ) b ∩ E
  have hE : IsOpen E := Metric.isOpen_ball.preimage (htc.comp continuous_real_toNNReal)
  have hO : IsOpen O := isOpen_Ioo.inter hE
  have hsE : (s : ℝ) ∈ E := by simpa [E, Radial.tip] using htip
  have hs2 : (s : ℝ) < b := NNReal.coe_lt_coe.2 (hs.2.trans_lt (half_lt_self hb))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hE.mem_nhds hsE)
  let t : ℝ := s + min δ (b - (s : ℝ)) / 2
  have hm : 0 < min δ (b - (s : ℝ)) := lt_min hδ (sub_pos.2 hs2)
  have ht : t ∈ O := by
    refine ⟨⟨?_, ?_⟩, hball ?_⟩
    · dsimp [t]
      linarith [s.coe_nonneg]
    · dsimp [t]
      linarith [min_le_right δ (b - (s : ℝ))]
    · rw [Metric.mem_ball, Real.dist_eq]
      have heq : t - (s : ℝ) = min δ (b - (s : ℝ)) / 2 := by dsimp [t]; ring
      rw [heq, abs_of_pos (half_pos hm)]
      linarith [min_le_left δ (b - (s : ℝ))]
  have hsubset : O ⊆ Icc (0 : ℝ) b := inter_subset_left.trans Ioo_subset_Icc_self
  have hpos : 0 < (volume.restrict (Icc (0 : ℝ) b)) O := by
    rw [Measure.restrict_apply hO.measurableSet, inter_eq_left.2 hsubset]
    exact hO.measure_pos volume ⟨t, ht⟩
  have hnot : ¬ ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) b), t ∉ O :=
    fun h => (ne_of_gt hpos) (measure_eq_zero_iff_ae_notMem.2 h)
  have hreal : ∃ u ∈ O, r.oneGap u.toNNReal ∈ Ioo 0 (2 * π) := by
    by_contra! hn
    exact hnot ((hocc b).1.mono fun u hu huO => hn u huO hu)
  obtain ⟨u, hu, hgap⟩ := hreal
  let F := O ∩ (fun t : ℝ => r.oneGap t.toNNReal) ⁻¹' Ioo 0 (2 * π)
  have hF : IsOpen F :=
    hO.inter (isOpen_Ioo.preimage (hc.comp continuous_real_toNNReal))
  have hRat : Dense (range fun p : ℚ => (p : ℝ)) := Rat.denseRange_cast
  obtain ⟨v, ⟨q, rfl⟩, hv⟩ := hRat.exists_mem_open hF ⟨u, hu, hgap⟩
  have hq' : (0 : ℝ) < q := hv.1.1.1
  exact ⟨q, by exact_mod_cast hq', hv.1.1.2, hv.1.2, hv.2⟩

/-- The margins of the start event are `1/(n+2)`. -/
def mar (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

theorem mar_pos (n : ℕ) : 0 < mar n := by unfold mar; positivity

theorem mar_small {a : ℝ} (ha : 0 < a) : ∃ n, mar n < a := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / a)
  refine ⟨n, (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 2)).2 ?_⟩
  have h := (div_lt_iff₀ ha).1 hn
  nlinarith

theorem mar_lt_pi (n : ℕ) : mar n < π := by
  have hn : (0 : ℝ) ≤ n := by positivity
  exact ((div_le_iff₀ (by positivity : 0 < (n : ℝ) + 2)).2
    (show 1 ≤ 1 * ((n : ℝ) + 2) by linarith)).trans_lt (by linarith [Real.pi_gt_three])

/-- An interior tip and an interior gap put the path in one of the start events. -/
theorem mem_startEvent {r : Radial} {s : ℝ≥0} (hW : Continuous r.W) (hgen : diskGenerated r.W s)
    (htip : r.tip s ∈ D) (hE : r.oneGap s ∈ Ioo 0 (2 * π)) :
    ∃ n m, r.past s ∈ startEvent s (mar n) (1 - mar m) := by
  have hv : cis (r.W s) ∈ closure D := RadSew.mem_closure_D_cis _
  let a := (1 + ‖r.tip s‖) / 2
  have ht : ‖r.tip s‖ < a := by dsimp [a]; linarith [mem_ball_zero_iff.1 htip]
  have ha : a < 1 := by dsimp [a]; linarith [mem_ball_zero_iff.1 htip]
  have hcont := (hgen.1.continuousWithinAt hv).norm
  have hmem : {v | ‖r.inv s v‖ < a} ∈ 𝓝[closure D] (cis (r.W s)) := hcont (Iio_mem_nhds ht)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hmem
  obtain ⟨n, hn⟩ := mar_small (lt_min hε (lt_min hE.1 (sub_pos.2 hE.2)))
  obtain ⟨m, hm⟩ := mar_small (sub_pos.2 ha)
  refine ⟨n, m, ?_, fun z hz hdist => ?_⟩
  · have hg₁ : mar n < r.oneGap s := hn.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hg₂ : mar n < 2 * π - r.oneGap s :=
      hn.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    simpa only [Radial.past, min_self, Radial.oneGap] using
      (show r.oneGap s ∈ Icc (mar n) (2 * π - mar n) from ⟨hg₁.le, by linarith⟩)
  · rw [inv_eq_past hW s hz.2]
    have hzdist : ‖z - cis (r.W s)‖ < mar n := by simpa [Radial.past] using hdist
    have hnε : mar n < ε := hn.trans_le (min_le_left _ _)
    have hb : ‖r.inv s z‖ < a := hball ⟨by simpa [dist_eq_norm] using hzdist.trans hnε,
      subset_closure hz.2⟩
    linarith

/-- **The start event at a small time.** -/
theorem exists_pos_smallStart {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    (hx : x ∈ Icc (0 : ℝ) (2 * π)) :
    ∃ s : ℝ≥0, 0 < s ∧ (s : ℝ) ≤ 1 / 20 ∧ ∃ δ ∈ Ioo 0 π, ∃ c < 1,
      0 < OneRadial q ρ μ w x ((fun r => r.past s) ⁻¹' (startEvent s δ c ∩ smallEvent s)) := by
  let P := OneRadial q ρ μ w x
  have hP : IsProbabilityMeasure P := N20_1G.prob hρ hx
  let F (i : ℚ × ℕ × ℕ) : Set Radial := {r | 0 < i.1 ∧ (i.1 : ℝ) ≤ 1 / 20 ∧
    r.past (i.1 : ℝ).toNNReal ∈
      startEvent (i.1 : ℝ).toNNReal (mar i.2.1) (1 - mar i.2.2) ∩ smallEvent (i.1 : ℝ).toNNReal}
  have hae : ∀ᵐ r ∂P, r ∈ ⋃ i, F i := by
    filter_upwards [N20_1G.good hq (μ := μ) (w := w) hρ hx,
      ae_force_regularity hq (w := w) (μ := μ) hρ hx] with r hr hg
    have hW := hr.2.2.1
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ≥0), |r.W t - r.W 0| < 1 / 2 :=
      ((hW.sub continuous_const).abs.tendsto' 0 0 (by simp)).eventually (Iio_mem_nhds (by norm_num))
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
    let b : ℝ≥0 := min ε.toNNReal (1 / 20)
    have hb : 0 < b := lt_min (Real.toNNReal_pos.2 hε) (by norm_num)
    obtain ⟨p, hp, hpb, ht, hxg⟩ :=
      exists_small_interior hW hr.2.1 hr.1 hg.2.1 (fun t => (hg.2.2 t).1) hb
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have hb1 : (b : ℝ) ≤ ε := by
      have : b ≤ ε.toNNReal := min_le_left _ _
      have := NNReal.coe_le_coe.2 this
      rwa [Real.coe_toNNReal _ hε.le] at this
    have hb2 : (b : ℝ) ≤ 1 / 20 := by
      have : b ≤ 1 / 20 := min_le_right _ _
      have := NNReal.coe_le_coe.2 this
      simpa using this
    obtain ⟨n, m, h3⟩ := mem_startEvent hW
      (hr.2.1.2 _ (by rw [hr.1]; exact ENNReal.coe_lt_top)) ht hxg
    refine mem_iUnion.2 ⟨(p, n, m), hp, hpb.le.trans hb2, h3, (smallEvent_iff hW).2 fun t ht => ?_⟩
    refine (h2 ?_).le
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg]
    have h4 := NNReal.coe_le_coe.2 ht
    rw [Real.coe_toNNReal _ hp'.le] at h4
    linarith
  obtain ⟨i, hi⟩ : ∃ i, 0 < P (F i) := by
    by_contra! h
    have hn : P (⋃ i, F i) = 0 := measure_iUnion_null_iff.2 fun p => le_antisymm (h p) bot_le
    have he : ∀ᵐ _r ∂P, False := by
      filter_upwards [hae, measure_eq_zero_iff_ae_notMem.1 hn] with r h₁ h₂
      exact h₂ h₁
    have hzero : P univ = 0 := by simpa using ae_iff.1 he
    exact one_ne_zero (measure_univ.symm.trans hzero)
  have hne : (F i).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h, measure_empty] at hi
    exact lt_irrefl _ hi
  obtain ⟨r, hr1, hr2, -⟩ := hne
  have hr1' : (0 : ℝ) < i.1 := by exact_mod_cast hr1
  exact ⟨(i.1 : ℝ).toNNReal, Real.toNNReal_pos.2 hr1', by rwa [Real.coe_toNNReal _ hr1'.le],
    mar i.2.1, ⟨mar_pos _, mar_lt_pi _⟩, 1 - mar i.2.2, by linarith [mar_pos i.2.2],
    hi.trans_le (measure_mono fun _ h => h.2.2)⟩

/-- The start event, then the hold. -/
theorem pos_smallHeld {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    (hx : x ∈ Icc (0 : ℝ) (2 * π)) {s T : ℝ≥0} {δ c ε η : ℝ}
    (hδ : δ ∈ Ioo 0 π) (hε : 0 < ε) (hη : 0 < η)
    (hT : ∀ y, |N20_1W.holdGap y T - π| < η / 2)
    (hstart : 0 < OneRadial q ρ μ w x
      ((fun r => r.past s) ⁻¹' (startEvent s δ c ∩ smallEvent s))) :
    0 < OneRadial q ρ μ w x ((fun r => r.past (s + T)) ⁻¹'
      (heldStartEvent s T δ c ε η ∩ cut s ⁻¹' smallEvent s)) := by
  have hm := (measurable_past T) (measurableSet_holdEvent T ε η)
  have h := concat_pos hq hρ hx s ((measurableSet_startEvent s δ c).inter (measurableSet_smallEvent s))
    hm hstart (by
    intro r hr
    have hg : r.oneGap s ∈ Icc δ (2 * π - δ) := by
      simpa [Radial.past, Radial.oneGap] using hr.1.1
    exact holdEvent_pos hq hρ hδ hε hη hg (hT _))
  refine h.trans_le (measure_mono fun r hr => ⟨past_mem_heldStartEvent.2 ⟨hr.1.1, hr.2⟩, ?_⟩)
  change cut s (r.past (s + T)) ∈ smallEvent s
  rw [cut_past le_self_add]
  exact hr.1.2

end IGBlueprint.Lib.N56_7Fin
