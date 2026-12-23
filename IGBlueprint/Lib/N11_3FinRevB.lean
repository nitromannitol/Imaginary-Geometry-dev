import IGBlueprint.Lib.N11_3FinRev
import IGBlueprint.Lib.N11_3FinDep
import IGBlueprint.Lib.N3_2

/-! # Node 11.3: the reversal of a chord whose weights cancel -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_3Fin

open IGBlueprint IGBlueprint.Lib.N11_1FinFin
open IGBlueprint.Lib.N14_4 (mapOnTrace mapOnTrace_apply measurable_mapOnTrace)


variable {d : ChordData} {k : ℝ}

/-- The physical path in the original direction, from a chord of the reversed data. -/
def flip (d : ChordData) (c : Curve) : Curve := (mapOnTrace (closure half) (d.f ∘ exchange) c).rev

theorem flip_cont (hd : d.good) : ContinuousOn (d.f ∘ exchange) (closure half) :=
  hd.2.1.2.comp N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange

theorem flip_meas (hd : d.good) : Measurable (flip d) := meas_rev.comp (measurable_mapOnTrace half_compact (flip_cont hd))

theorem flip_apply (hd : d.good) {c : Curve} (hc : c.trace ⊆ closure half) : flip d (changeEnds c) = c.map d.f := by
  have h1 : c.rev.trace ⊆ closure half := N3_2.trace_rev_subset isClosed_closure hc
  unfold flip
  rw [mapOnTrace_apply (N17_2Ends.trace_changeEnds_subset hc)]
  unfold changeEnds
  rw [N17_2Chart.map_map half_compact half_compact h1 N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange
    (flip_cont hd)]
  have e : (d.f ∘ exchange) ∘ exchange = d.f := funext fun z => congrArg d.f (N3_2.exchange_exchange z)
  rw [e, ← N3_2.rev_map half_compact hc hd.2.1.2, N14_1.rev_rev_curve]

theorem law_flip (hk : ordinary k) (hd : d.good) : d.law k = (reverseLaw (chordal k d.w)).map (flip d) := by
  show (chordal k d.w).map (fun c => c.map d.f) = _
  rw [reverseLaw, Measure.map_map (flip_meas hd) N17_2Rev.measurable_changeEnds]
  refine Measure.map_congr ?_
  filter_upwards [ae_trace_half hk hd.1] with c hc using (flip_apply hd hc).symm

theorem law_flip' (hk : ordinary k) (hd : d.good) (hl : d.w.legal) :
    (d.reverse.law k).map Curve.rev = (chordal k d.w.check).map (flip d) := by
  have hae := ae_trace_half hk (N5_2.ready_of_legal (N7_1K.legal_check hl))
  have hm : AEMeasurable (fun c : Curve => c.map (d.f ∘ exchange)) (chordal k d.w.check) :=
    N17_2Chart.aemeasurable_map half_compact (flip_cont hd) hae
  show ((chordal k d.w.check).map fun c => c.map (d.f ∘ exchange)).map _ = _
  rw [AEMeasurable.map_map_of_aemeasurable meas_rev.aemeasurable hm]
  refine Measure.map_congr ?_
  filter_upwards [hae] with c hc
  show (c.map (d.f ∘ exchange)).rev = (mapOnTrace (closure half) (d.f ∘ exchange) c).rev
  rw [mapOnTrace_apply hc]

theorem flip_le (hd : d.good) {μ ν : Measure Curve} {C : ℝ≥0∞} {G : Set Curve} (hG : MeasurableSet G)
    (h : ν.restrict (flip d ⁻¹' G) ≤ C • μ.restrict (flip d ⁻¹' G)) :
    (ν.map (flip d)).restrict G ≤ C • (μ.map (flip d)).restrict G := by
  rw [Measure.restrict_map (flip_meas hd) hG, Measure.restrict_map (flip_meas hd) hG,
    ← Measure.map_smul (hf := (flip_meas hd).aemeasurable)]
  exact Measure.map_mono h (flip_meas hd)

theorem small_radius {a C δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∃ ε ∈ Ioo (0 : ℝ) (1 / 32), ε ≤ δ ^ 2 / 8 ∧ C * (2 * ε) ^ a ≤ 1 / 4 := by
  have hc : Continuous fun ε : ℝ => C * (2 * ε) ^ a :=
    continuous_const.mul ((Real.continuous_rpow_const ha.le).comp (continuous_const.mul continuous_id))
  have h1 : Tendsto (fun ε : ℝ => C * (2 * ε) ^ a) (𝓝[>] 0) (𝓝 0) := by
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [Real.zero_rpow ha.ne'] using this
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C * (2 * ε) ^ a < 1 / 4 := h1.eventually (gt_mem_nhds (by norm_num))
  have h3 : Ioo (0 : ℝ) (min (1 / 32) (δ ^ 2 / 8)) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
  obtain ⟨ε, e1, e2⟩ := (h2.and h3).exists
  exact ⟨ε, ⟨e2.1, e2.2.trans_le (min_le_left _ _)⟩, (e2.2.trans_le (min_le_right _ _)).le, e1.le⟩

/-- **The second fact.** -/
theorem reverse : Reverse := by
  intro k δ hk hδ r hr
  set ρ := min 0 (min (r .left) (r .right)) with hρ
  set B := max 0 (max (r .left) (r .right)) with hB
  have hρ2 : -2 < ρ := lt_min (by norm_num) (lt_min (hr _) (hr _))
  obtain ⟨a, C, ha, hC, hcap⟩ := N10_6Fin.cap_both (B := B) hk (le_max_left _ _) hρ2
  obtain ⟨ε, hε, hεδ, hεC⟩ := small_radius (C := C) ha hδ
  set m := |reversalExponent k (r .right)| + |reversalExponent k (r .left)| with hm
  set q := (48 / ε) ^ m with hq
  have hq1 : 1 ≤ q := Real.one_le_rpow (by rw [le_div_iff₀ hε.1]; linarith [hε.2]) (by positivity)
  have hqq : 1 < 2 * q * q := by nlinarith
  refine ⟨Real.log (2 * q * q), Real.log_pos hqq, fun d b hd hb G hG hoff => ?_⟩
  rw [Real.exp_log (by linarith)]
  have hw := fun s => (hb s).2
  have hbpos : ∀ s, 0 < b s := fun s => hδ.trans_le (hb s).1.1
  have hsg : ∀ s : Side, |s.sign| = 1 := fun s => by cases s <;> simp [Side.sign]
  have hb0 : ∀ s, s.sign * b s ≠ 0 := fun s => mul_ne_zero (abs_pos.1 (by rw [hsg]; exact one_pos)) (hbpos s).ne'
  have hbδ : ∀ s, |s.sign * b s| ≤ δ⁻¹ := fun s => by rw [abs_mul, hsg, one_mul, abs_of_pos (hbpos s)]; exact (hb s).1.2
  have hl : d.w.legal := legal_of hr hd.1.1 hw
  have hlc := N7_1K.legal_check hl
  have hrc := N5_2.ready_of_legal hlc
  have i1 : IsProbabilityMeasure (chordal k d.w) := StageLaw.isProbabilityMeasure_chordal hk.1 hl.1
  have i2 : IsProbabilityMeasure (chordal k d.w.check) := StageLaw.isProbabilityMeasure_chordal hk.1 hlc.1
  have me := N17_2Rev.measurable_changeEnds
  have i3 : IsProbabilityMeasure (reverseLaw (chordal k d.w)) := (Measure.isProbabilityMeasure_map_iff me.aemeasurable).2 i1
  have hbv : ∀ s z, 0 ≤ z → ρ ≤ d.w.cum s z ∧ d.w.cum s z ≤ B := fun s z hz => by
    have h1 : ρ ≤ r s ∧ r s ≤ B := by
      cases s
      · exact ⟨(min_le_right _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_right _ _)⟩
      · exact ⟨(min_le_right _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
    rcases cum_two' hw s hz with e | e <;> rw [e]
    · exact h1
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
  have hbc : ∀ s z, 0 ≤ z → ρ ≤ d.w.check.cum s z ∧ d.w.check.cum s z ≤ B := fun s z hz => by
    obtain ⟨t, ht, e⟩ := N7_1K.cum_check d.w s.opp hz
    rw [show s.opp.opp = s by cases s <;> rfl] at e
    rw [e]; exact hbv _ t ht
  set u : Side → ℝ := fun s => -(s.sign * b s)⁻¹ with hu
  have hu0 : ∀ s, u s ≠ 0 := fun s => neg_ne_zero.2 (inv_ne_zero (hb0 s))
  set A : Set Curve := (N9_2.approaches (u .left) ε)ᶜ ∩ (N9_2.approaches (u .right) ε)ᶜ with hA
  have hAm : MeasurableSet A := (N10_1.measurableSet_approaches _ _).compl.inter (N10_1.measurableSet_approaches _ _).compl
  have hAc : Aᶜ = N9_2.approaches (u .left) ε ∪ N9_2.approaches (u .right) ε := by rw [hA, compl_inter, compl_compl, compl_compl]
  have hsum : ENNReal.ofReal (C * (2 * ε) ^ a) + ENNReal.ofReal (C * (2 * ε) ^ a) ≤ 2⁻¹ := by
    have := hε.1
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos two_pos]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hle : ENNReal.ofReal (C * ε ^ a) ≤ ENNReal.ofReal (C * (2 * ε) ^ a) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε.1.le (by linarith [hε.1]) ha.le) hC.le)
  have t1 : ε ∈ Ioo (0 : ℝ) (1 / 8) := ⟨hε.1, by linarith [hε.2]⟩
  have t2 : 2 * ε ∈ Ioo (0 : ℝ) (1 / 8) := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have g1 : chordal k d.w.check Aᶜ ≤ 2⁻¹ := by
    rw [hAc]
    exact (measure_union_le _ _).trans ((add_le_add ((hcap _ hrc hbc _ (hu0 _) ε t1).trans hle)
      ((hcap _ hrc hbc _ (hu0 _) ε t1).trans hle)).trans hsum)
  have g2 : reverseLaw (chordal k d.w) Aᶜ ≤ 2⁻¹ := by
    have h1 : ∀ s, reverseLaw (chordal k d.w) (N9_2.approaches (u s) ε) ≤ ENNReal.ofReal (C * (2 * ε) ^ a) := fun s => by
      rw [reverseLaw, Measure.map_apply me (N10_1.measurableSet_approaches _ _)]
      exact (measure_mono fun c hc => N10_6Fin.approach_flip (hb0 s) (by linarith [hε.2]) hc).trans
        (hcap _ hd.1 hbv _ (hb0 s) _ t2)
    rw [hAc]
    exact (measure_union_le _ _).trans ((add_le_add (h1 _) (h1 _)).trans hsum)
  have g3 : ∀ᵐ c ∂chordal k d.w.check, c ∈ A ∪ flip d ⁻¹' G → q⁻¹ ≤ powers k d.w c ∧ powers k d.w c ≤ q := by
    filter_upwards [N4_5I.C3a k d.w.check hk hrc hlc] with c hg hc
    have hch : halfChord c := ⟨hg.2.1, hg.2.2.1, hg.2.2.2.1⟩
    refine powers_between hw hb0 hg.1 hch ⟨hε.1, by linarith [hε.2]⟩ fun s => ?_
    rcases hc with hc | hc
    · cases s
      · exact hc.1
      · exact hc.2
    · have e : changeEnds (changeEnds c) = c := N6_5Fin.changeEnds_invol c
      have h1 : halfChord (changeEnds c) := ⟨by rw [N17_2Ends.start_changeEnds, hch.2.1]; exact N17_2Ends.exchange_pole,
        by rw [N17_2Ends.finish_changeEnds, hch.1]; exact N17_2Ends.exchange_pt_zero, N17_2Ends.trace_changeEnds_subset hch.2.2⟩
      have h2 : (changeEnds c).map d.f ∈ G := by
        rw [← flip_apply hd h1.2.2, e]; exact hc
      have h3 := off_mark hδ (hbδ s) hε.1 hεδ (hoff _ h1 (N6_6Pocket.simple_changeEnds hg.1) h2 s)
      intro h4
      refine h3 (N10_6Fin.approach_flip (hb0 s) (by linarith [hε.2]) ?_)
      rw [e]; exact h4
  obtain ⟨n1, n2⟩ := tilt_between (N13_1Fin.rev_word hk hl (most_one hw)) hAm (flip_meas hd hG) hq1 g1 g2 g3
  rw [law_flip hk hd, law_flip' hk hd hl]
  exact ⟨flip_le hd hG n1, flip_le hd hG n2⟩

end IGBlueprint.Lib.N11_3Fin
