import IGBlueprint.Lib.N20_1TurnEvent

set_option autoImplicit false
noncomputable section

open Set Topology Filter MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N20_1

open N20_1W N20_1X N20_1Z

/-- Driver displacement on countably many times and the force gap at the final time
of the hold. -/
def holdEvent (T : ℝ≥0) (ε η : ℝ) : Set Hist :=
  {h | (∀ t ∈ segmentSamples T, |h.1 t - h.1 0| ≤ ε) ∧
    |h.2.1 0 T - h.1 T - π| < η}

theorem measurableSet_holdEvent (T : ℝ≥0) (ε η : ℝ) : MeasurableSet (holdEvent T ε η) := by
  have hW (s : ℝ≥0) : Measurable fun h : Hist => h.1 s := (measurable_pi_apply s).comp measurable_fst
  have hV : Measurable fun h : Hist => h.2.1 0 T :=
    (measurable_pi_apply T).comp ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd))
  have heq : holdEvent T ε η = (⋂ t ∈ segmentSamples T, {h | |h.1 t - h.1 0| ≤ ε}) ∩
      {h | |h.2.1 0 T - h.1 T - π| < η} := by ext h; simp [holdEvent]
  rw [heq]
  exact (MeasurableSet.biInter (segmentSamples_countable T) fun t _ =>
    measurableSet_le ((hW t).sub (hW 0)).abs measurable_const).inter
      (measurableSet_lt (((hV.sub (hW T)).sub_const π).abs) measurable_const)

theorem holdEvent_spec {r : Radial} (hW : Continuous r.W) {T : ℝ≥0} {ε η : ℝ}
    (h : r.past T ∈ holdEvent T ε η) :
    (∀ t ≤ T, |r.W t - r.W 0| ≤ ε) ∧ |r.oneGap T - π| < η := by
  let K : Set ℝ≥0 := {t | |r.W t - r.W 0| ≤ ε}
  have hK : IsClosed K := isClosed_le (hW.sub continuous_const).abs continuous_const
  have hsub : segmentSamples T ⊆ K := by
    intro t ht
    have ht' := h.1 t ht
    simpa only [K, mem_ofPred_eq, Radial.past, min_eq_right (mem_Iic.1 (segmentSamples_subset T ht)),
      min_eq_right (show (0 : ℝ≥0) ≤ T from bot_le)]
      using ht'
  exact ⟨fun t ht => (Iic_subset_closure_segmentSamples T).trans (closure_minimal hsub hK) ht,
    by simpa [Radial.past, Radial.oneGap] using h.2⟩

/-- The hold event has positive probability from every force point on the initial
separated arc, for any positive tolerance in the driver. -/
theorem holdEvent_pos {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    {δ ε η : ℝ} (hδ : δ ∈ Ioo 0 π) (hε : 0 < ε) (hη : 0 < η)
    (hx : x ∈ Icc δ (2 * π - δ)) {T : ℝ≥0} (hT : |holdGap x T - π| < η / 2) :
    0 < OneRadial q ρ μ w x {r | r.past T ∈ holdEvent T ε η} := by
  let α := δ / 2
  let β := 2 * π - δ / 2
  have hα : 0 < α := half_pos hδ.1
  have hβ : β < 2 * π := by dsimp [β]; linarith [hδ.1]
  have hab : α ≤ β := by dsimp [α, β]; linarith [hδ.2, Real.pi_pos]
  let L := 1 / (2 * min (Real.sin (α / 2)) (Real.sin (β / 2)) ^ 2)
  let a := min (η / 2) (δ / 2)
  have ha : 0 < a := lt_min (half_pos hη) (half_pos hδ.1)
  let b := min (ε / 2) (a / (2 * Real.exp (L * T)))
  have hb : 0 < b := lt_min (half_pos hε) (by positivity)
  have hxe : x ∈ Ioo 0 (2 * π) := ⟨hδ.1.trans_le hx.1, hx.2.trans_lt (by linarith [hδ.1])⟩
  have hy (t : ℝ≥0) (_ : t ≤ T) : holdGap x t ∈ Icc (α + a) (β - a) := by
    have h := holdGap_mem hxe t.2
    have ha' : a ≤ δ / 2 := min_le_right _ _
    have hl : δ ≤ holdGap x (t : ℝ) := (le_min hx.1 hδ.2.le).trans h.1
    have hu : holdGap x (t : ℝ) ≤ 2 * π - δ :=
      h.2.trans (max_le hx.2 (by linarith [hδ.2]))
    exact ⟨by dsimp [α]; linarith, by dsimp [β]; linarith⟩
  have hbe : b * Real.exp (L * T) < a := by
    calc b * Real.exp (L * T) ≤ a / (2 * Real.exp (L * T)) * Real.exp (L * T) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
      _ = a / 2 := by field_simp
      _ < a := half_lt_self ha
  refine (tubeP_pos (μ := μ) (w := w) hq hρ (Ioo_subset_Icc_self hxe) hα hab hβ hb
      (y := fun t => holdGap x t) (δ := a) (ε₀ := 0) (c := 0) (y₀ := x)
      ((continuous_holdGap x).comp NNReal.continuous_coe) hy (fun t _ => holdGap_eq hxe t)
      (by simp) (by simpa only [add_zero] using hbe) (segmentSamples_subset T)).trans_le
      (measure_mono fun r hr => ?_)
  refine ⟨fun t ht => ?_, ?_⟩
  · have ht' := mem_Iic.1 (segmentSamples_subset T ht)
    have hb' : b ≤ ε / 2 := min_le_left _ _
    have h := (hr t ht).1
    simp only [zero_mul, sub_zero] at h
    have hle : |r.W t - r.W 0| ≤ ε := h.trans (by linarith)
    simpa only [Radial.past, min_eq_right ht', min_eq_right (show (0 : ℝ≥0) ≤ T from bot_le)]
      using hle
  · have h := (hr T (segmentSamples_mem T)).2
    have haη : a ≤ η / 2 := min_le_left _ _
    have hle : |r.oneGap T - π| < η := by
      rw [← sub_add_sub_cancel (r.oneGap T) (holdGap x T) π]
      exact (abs_add_le _ _).trans_lt (by linarith)
    simpa [Radial.past, Radial.oneGap] using hle

end IGBlueprint.Lib.N20_1
