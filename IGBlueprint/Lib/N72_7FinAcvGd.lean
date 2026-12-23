import IGBlueprint.Lib.N72_7FinAcvCov
import IGBlueprint.Lib.N63_5FinRdm
import IGBlueprint.Lib.N72_5FinTpg

/-!
# Node 72.7, `WinStep`: the good paths of a random word

`Gd b r`: a Borel condition on the word `b` and the path `r` together. It gives all that is known of the paths (`gd_good`), and for each legal word almost every path has it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Acn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N50_2Fin (rlim meas_rlim)

/-- The good paths. -/
def Gd (b : CircleWord) (r : Radial) : Prop :=
  (r ∈ N21_3.Cset ∧ r.life = ⊤) ∧ (N21_1Pair.radialValidityEvent b.data.length r ∧ rlim r) ∧ r.W 0 = b.w

theorem gd_meas : MeasurableSet {q : CircleWord × DiskPair | Gd q.1 q.2.1} := by
  have hr : Measurable fun q : CircleWord × DiskPair => q.2.1 := measurable_snd.fst
  refine MeasurableSet.inter (MeasurableSet.inter (hr N21_3.measurableSet_Cset) ((N21_2Fin.measurable_radlife.comp hr) (measurableSet_singleton ⊤)))
    (MeasurableSet.inter (MeasurableSet.inter ?_ (hr (measurableSet_setOfPred.2 meas_rlim))) ?_)
  · have e : {q : CircleWord × DiskPair | N21_1Pair.radialValidityEvent q.1.data.length q.2.1} =
        ⋃ N : ℕ, {q : CircleWord × DiskPair | q.1.data.length = N} ∩ {q | N21_1Pair.radialValidityEvent N q.2.1} := by
      ext q; simp
    show MeasurableSet {q : CircleWord × DiskPair | N21_1Pair.radialValidityEvent q.1.data.length q.2.1}
    rw [e]
    exact MeasurableSet.iUnion fun N => ((N21_1Pair.measurable_wordLength.comp measurable_fst) (measurableSet_singleton N)).inter
      (hr (measurableSet_setOfPred.2 (N21_1Pair.measurable_radialValidityEvent N)))
  · exact measurableSet_eq_fun ((N21_2Fin.measurable_radW 0).comp hr) (RMk.measurable_cw.comp measurable_fst)

/-- (ADAPTED COPY of `N63_5Fin.rgd_of'`.) -/
theorem gd_good {b : CircleWord} {r : Radial} (h : Gd b r) : Whole r ∧ N23_1Fin.AllGen r.W ∧ r.W 0 = b.w := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h
  have hA := N40_2Cor.allGen_of_event h2 h1 h3
  have hv := N21_1Pair.radialValidityEvent_valid h1 h3
  refine ⟨⟨h2, hv, ?_, h1.1⟩, hA, h5⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h4 n
  refine ⟨N + 1, fun t ht => ?_⟩
  rw [dist_zero_right]
  refine lt_of_le_of_lt ?_ hn
  have hc : ContinuousAt (fun s : ℝ => ‖r.tip s.toNNReal‖) t := ((N50_2Fin.cont_tip hA).comp continuous_real_toNNReal).norm.continuousAt
  by_contra hlt
  push Not at hlt
  have h6 : ∀ᶠ s : ℝ in 𝓝 (t : ℝ), 1 / ((n : ℝ) + 1) < ‖r.tip s.toNNReal‖ :=
    hc.eventually (lt_mem_nhds (by show _ < ‖r.tip (t : ℝ).toNNReal‖; rw [Real.toNNReal_coe]; exact hlt))
  have h7 : ∀ᶠ s : ℝ in 𝓝 (t : ℝ), (N : ℝ) < s := lt_mem_nhds (by
    have : ((N + 1 : ℝ≥0) : ℝ) ≤ t := NNReal.coe_le_coe.2 ht
    push_cast at this; linarith)
  obtain ⟨_, ⟨q, rfl⟩, s1, s2⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).inter_nhds_nonempty (h6.and h7)
  have h8 := hN q s2.le
  rw [N50_2Fin.tip_rat hA] at h8
  exact absurd h8 (not_le.2 s1)

theorem gd_ae {K β C : ℝ} (hK : 0 < K) {b : CircleWord} (hb : b.legal) : ∀ᵐ x ∂diskK K β C b, Gd b x.1 := by
  have hm : (diskK K β C b).map Prod.fst = radial K (β / √K) b := ((N35_2Fin.diskK_spec K β C hK).2 _ hb.1).1.1
  have hsol := N24_1Fin.ae_solves (μ := β / √K) hK hb.1 (N24_2Fin.not_killed_of_legal hb)
  have key : ∀ᵐ r ∂radial K (β / √K) b, Gd b r := by
    filter_upwards [N72_5Fin.ae_whole (μ := β / √K) hK hb, RepDisk.ae_cont (μ := β / √K) hK hb.1, N21_1Pair.ae_radialValidityEvent (μ := β / √K) hK hb.1, hsol] with r e hc hv hs
    have hA := N40_2Cor.allGen_of_event e.life hc hv
    refine ⟨⟨hc, e.life⟩, ⟨hv, fun n => ?_⟩, hs.2.1⟩
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.1 e.lim) (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_ge (T : ℝ)
    refine ⟨N, fun t ht => ?_⟩
    have h4 := hT (t : ℝ).toNNReal (NNReal.coe_le_coe.1 (by rw [Real.coe_toNNReal _ ((Nat.cast_nonneg N).trans ht)]; exact hN.trans ht))
    rw [dist_zero_right] at h4
    rw [N50_2Fin.tip_rat hA]; exact h4.le
  rw [← hm] at key
  exact ae_of_ae_map measurable_fst.aemeasurable key

end IGBlueprint.Lib.N72_7Fin.Acn
