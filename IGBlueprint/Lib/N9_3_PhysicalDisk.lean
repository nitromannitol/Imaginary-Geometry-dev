import IGBlueprint.Bands
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N10_2Ext
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N25_1ZeroOnly
import IGBlueprint.Lib.N25_2Dual
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N9_3_MakeTest
import IGBlueprint.Lib.N9_3_DiskEstimate
import IGBlueprint.Lib.N9_3_CapHit
import IGBlueprint.Lib.N9_3_PowerCost

/-! 9.3/20. The physical ball estimate. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3

open IGBlueprint IGBlueprint.Lib

theorem PhysicalDisk (k B : ℝ) (hk : ordinary k) (hB : 0 ≤ B) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
    ∀ (w : Word) (s : Side), w.ready →
    (∀ t, 0 ≤ t → avoid k ≤ w.cum s t) →
    (∀ t, 0 ≤ t → w.cum s.opp t ≤ B) →
    ∀ (f : SphereMap) (U : Region), Extended f half U → U ⊆ half →
    ∀ (x : ℂ) (v r : ℝ), 0 < v → v < r/4 → pt x ∉ U →
    Disjoint (pt '' Metric.ball x r) (f '' closure s.opp.physicalRay) →
    (chordal k w).real {c | ((c.map f).finiteTrace ∩ Metric.ball x v).Nonempty}
      ≤ C * (v/r)^a := by
  have havoid : -2 < avoid k := by unfold avoid; linarith [hk.1]
  obtain ⟨α, C₀, hα, hC₀, hcap⟩ := N10_1.cap_estimate k B (avoid k) (avoid k) hk hB havoid
  obtain ⟨E₀, hE₀, hext⟩ := N10_2Ext.exists_ext
  obtain ⟨K, c, hK, hc, h102⟩ := N10_2.n10_2_of_ext hE₀ hext (max (C₀ * 2^α) (16^α)) α
    (lt_max_of_lt_left (mul_pos hC₀ (Real.rpow_pos_of_pos two_pos _))) hα
  obtain ⟨C, a, hC, ha, hpow⟩ := PowerCost hK hc
  refine ⟨C, a, hC, ha, fun w s hw hi ho f U hf hu x v r hv hvr hx hd => ?_⟩
  have hprob : IsProbabilityMeasure (chordal k w) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  refine hpow v r _ hv hvr measureReal_le_one ?_
  intro hE
  obtain ⟨R, hR, harea, hbank, hcost⟩ := MakeTest hf hu hv hvr hx hd
  have hdisk := DiskEstimate hk hC₀ hα hcap hw hi ho R hbank
  have hr : 0 < r := by linarith
  have hlog : 0 < Real.log (r/(2*v)) := by
    refine Real.log_pos ?_
    rw [one_lt_div (by positivity)]; linarith
  have hE0 : 0 < 256 * π / Real.log (r/(2*v)) := div_pos (by positivity) hlog
  have h := (h102 k w hk hw (fun _ : Unit => R) _ hE0.le hE (fun _ => ⟨hR, hdisk⟩)
    (fun i j h => absurd (Subsingleton.elim i j) h) (fun F => ?_)).2 hE0
  · refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) h
    filter_upwards [N3_2.ae_trace hk.1 hw.1] with γ hγ
    intro hit
    exact ⟨(), harea ▸ CapHit hf hu hv hvr hx hd γ hγ hit⟩
  · refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
      (fun _ _ _ => hR.2.2.2.2.2.2.2.2.2.1)).trans ?_
    simp [hcost]

end IGBlueprint.Lib.N9_3
