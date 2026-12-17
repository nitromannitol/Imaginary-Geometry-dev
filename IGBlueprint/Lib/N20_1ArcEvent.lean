import IGBlueprint.Lib.N20_1StartEvent
import IGBlueprint.Lib.N20_1HoldEvent
import IGBlueprint.Lib.N20_1RecordScreen

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N20_1

open N20_1X N20_1Z

/-- Read the angular coordinates of a shifted history. -/
def shiftHistory (s : ℝ≥0) (h : Hist) : Hist :=
  (fun t => h.1 (s + t), fun i t => h.2.1 i (s + t), h.2.2)

theorem measurable_shiftHistory (s : ℝ≥0) : Measurable (shiftHistory s) := by
  refine Measurable.prodMk (Measurable.of_eval fun t => (measurable_pi_apply _).comp measurable_fst)
    (Measurable.prodMk (Measurable.of_eval fun i => Measurable.of_eval fun t => ?_)
      (measurable_snd.comp measurable_snd))
  exact (measurable_pi_apply (s + t)).comp ((measurable_pi_apply i).comp
    (measurable_fst.comp measurable_snd))

/-- At the end of the hold, both the starting arc and the held driver remain in
the recorded past. -/
def heldStartEvent (s T : ℝ≥0) (δ c ε η : ℝ) : Set Hist :=
  cut s ⁻¹' startEvent s δ c ∩ shiftHistory s ⁻¹' holdEvent T ε η

theorem measurableSet_heldStartEvent (s T : ℝ≥0) (δ c ε η : ℝ) :
    MeasurableSet (heldStartEvent s T δ c ε η) :=
  ((measurable_cut s) (measurableSet_startEvent s δ c)).inter
    ((measurable_shiftHistory s) (measurableSet_holdEvent T ε η))

theorem past_mem_heldStartEvent {r : Radial} {s T : ℝ≥0} {δ c ε η : ℝ} :
    r.past (s + T) ∈ heldStartEvent s T δ c ε η ↔
      r.past s ∈ startEvent s δ c ∧ (r.rest s).past T ∈ holdEvent T ε η := by
  change cut s (r.past (s + T)) ∈ startEvent s δ c ∧
    shiftHistory s (r.past (s + T)) ∈ holdEvent T ε η ↔ _
  rw [cut_past le_self_add]
  have hmin (t : ℝ≥0) : min (s + T) (s + t) = s + min T t := by
    rcases le_total T t with h | h
    · rw [min_eq_left h, min_eq_left (show s + T ≤ s + t by gcongr)]
    · rw [min_eq_right h, min_eq_right (show s + t ≤ s + T by gcongr)]
  simp only [holdEvent, mem_ofPred_eq, shiftHistory, Radial.past, Radial.rest, hmin]

theorem pos_heldStartEvent {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    (hx : x ∈ Icc (0 : ℝ) (2 * π)) {s T : ℝ≥0} {δ c ε η : ℝ}
    (hδ : δ ∈ Ioo 0 π) (hε : 0 < ε) (hη : 0 < η)
    (hT : ∀ y, |N20_1W.holdGap y T - π| < η / 2)
    (hstart : 0 < OneRadial q ρ μ w x ((fun r => r.past s) ⁻¹' startEvent s δ c)) :
    0 < OneRadial q ρ μ w x ((fun r => r.past (s + T)) ⁻¹' heldStartEvent s T δ c ε η) := by
  have hm := (measurable_past T) (measurableSet_holdEvent T ε η)
  have h := concat_pos hq hρ hx s (measurableSet_startEvent s δ c) hm hstart (by
    intro r hr
    have hg : r.oneGap s ∈ Icc δ (2 * π - δ) := by
      simpa [Radial.past, Radial.oneGap] using hr.1
    exact holdEvent_pos hq hρ hδ hε hη hg (hT _))
  exact h.trans_le (measure_mono fun _ hr => past_mem_heldStartEvent.2 hr)

/-- Conditions for the short separated turn, evaluated on a history frozen at
the first level visit. -/
def turnHistory (s T : ℝ≥0) : Set Hist :=
  {h | ∀ t ∈ segmentSamples T, |h.1 (s + t) - h.1 s| ≤ 1 / 2 ∧
    h.2.1 0 (s + t) - h.1 (s + t) ∈ Icc (π / 2) (3 * π / 2)}

theorem measurableSet_turnHistory (s T : ℝ≥0) : MeasurableSet (turnHistory s T) := by
  have he : turnHistory s T = ⋂ t ∈ segmentSamples T,
      {h | |h.1 (s + t) - h.1 s| ≤ 1 / 2} ∩
        {h | h.2.1 0 (s + t) - h.1 (s + t) ∈ Icc (π / 2) (3 * π / 2)} := by
    ext h
    simp [turnHistory]
  rw [he]
  have hW (t : ℝ≥0) : Measurable fun h : Hist => h.1 t := (measurable_pi_apply t).comp measurable_fst
  have hV (t : ℝ≥0) : Measurable fun h : Hist => h.2.1 0 t :=
    (measurable_pi_apply t).comp ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd))
  exact MeasurableSet.biInter (segmentSamples_countable T) fun t _ =>
    (measurableSet_le ((hW (s + t)).sub (hW s)).abs measurable_const).inter
      (((hV (s + t)).sub (hW (s + t))) measurableSet_Icc)

theorem turnHistory_of_turn {r : Radial} {s T v : ℝ≥0} (hsv : s ≤ v) (hv : v ≤ s + T)
    (h : ∀ t ≤ T, |r.W (s + t) - r.W s| ≤ 1 / 2 ∧ r.oneGap (s + t) ∈ Icc (π / 2) (3 * π / 2)) :
    r.past v ∈ turnHistory s T := by
  intro t ht
  let u := min v (s + t) - s
  have hsu : s ≤ min v (s + t) := le_min hsv le_self_add
  have hu : s + u = min v (s + t) := add_tsub_cancel_of_le hsu
  have hu' : u ≤ T := tsub_le_iff_right.2 ((min_le_left _ _).trans (by simpa [add_comm] using hv))
  simpa only [Radial.past, min_eq_right hsv, hu, Radial.oneGap] using h u hu'

theorem turnHistory_spec {r : Radial} (hW : Continuous r.W) (hg : Continuous r.oneGap)
    {s T v : ℝ≥0} (hsv : s ≤ v) (hv : v ≤ s + T) (h : r.past v ∈ turnHistory s T) :
    ∀ t ≤ v - s, |r.W (s + t) - r.W s| ≤ 1 / 2 ∧ r.oneGap (s + t) ∈ Icc (π / 2) (3 * π / 2) := by
  let f (t : ℝ≥0) := min v (s + t)
  have hf : Continuous f := continuous_const.min (continuous_const.add continuous_id)
  let K : Set ℝ≥0 := {t | |r.W (f t) - r.W s| ≤ 1 / 2 ∧ r.oneGap (f t) ∈ Icc (π / 2) (3 * π / 2)}
  have hK : IsClosed K :=
    (isClosed_le ((hW.comp hf).sub continuous_const).abs continuous_const).inter
      (isClosed_Icc.preimage (hg.comp hf))
  have hsub : segmentSamples T ⊆ K := by
    intro t ht
    simpa only [K, f, mem_ofPred_eq, Radial.past, min_eq_right hsv, Radial.oneGap] using h t ht
  intro t ht
  have hst : s + t ≤ v := by
    calc
      s + t ≤ s + (v - s) := by gcongr
      _ = v := add_tsub_cancel_of_le hsv
  have htT : t ≤ T := ht.trans (tsub_le_iff_right.2 (by simpa [add_comm] using hv))
  have htK := (Iic_subset_closure_segmentSamples T).trans (closure_minimal hsub hK) htT
  simpa only [K, f, mem_ofPred_eq, min_eq_right hst] using htK

/-- The opposite signs at the two turning times force a visit before the cap. -/
theorem levelStop_lt_of_crossing {r : Radial} (hg : Continuous r.oneGap) {s a b : ℝ≥0}
    (hsa : s ≤ a) (hab : a ≤ b) (hla : r.oneGap a < π) (hlb : π < r.oneGap b) :
    levelStop π s b r < b := by
  have hIVT := intermediate_value_Icc hab hg.continuousOn
    (show π ∈ Icc (r.oneGap a) (r.oneGap b) from ⟨hla.le, hlb.le⟩)
  obtain ⟨u, hu, he⟩ := hIVT
  have hub : u < b := lt_of_le_of_ne hu.2 (fun heu => hlb.ne' (heu ▸ he))
  exact ((levelStop_le_iff hg hub).2 ⟨u, ⟨hsa.trans hu.1, le_rfl⟩, he⟩).trans_lt hub

end IGBlueprint.Lib.N20_1
