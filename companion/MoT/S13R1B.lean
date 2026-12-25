import MoT.S13R1A

/-!
# 13.R1, part B: the gauge of a bead of any regular chain

The scale is the one at which the half-disk has the area `min (1, half of the area)`; so it exists for beads of infinite area too.
`gg γ h` is the scale, `nn γ h` the field in this chart, `ar γ h` the area (`0` if there is no scale). They are Borel and follow the dilations for EVERY
field, because they are read from all dilations at once (`Tot`, `Mass`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13R1

open Anc

variable {γ : ℝ}

/-- The size to be reached. -/
def tgt (γ : ℝ) (h : HField) : ℝ≥0∞ := min 1 (Tot γ h / 2)

/-- The supremum of the radii with less than this area. -/
def gg (γ : ℝ) (h : HField) : ℝ≥0∞ := ⨆ q : ℚ, if 0 < (q : ℝ) ∧ Mass γ h q < tgt γ h then ENNReal.ofReal q else 0

theorem tgt_dl (h : HField) {t : ℝ} (ht : 0 < t) : tgt γ (dl γ t h) = tgt γ h := by unfold tgt; rw [tot_dl h ht]

theorem le_gg {h : HField} {r : ℝ} (hr : Mass γ h r < tgt γ h) : ENNReal.ofReal r ≤ gg γ h := by
  refine le_of_forall_lt fun c hc => ?_
  have hc' : c ≠ ⊤ := (hc.trans_le le_top).ne
  rw [ENNReal.lt_ofReal_iff_toReal_lt hc'] at hc
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn hc
  have h0 : 0 < (q : ℝ) := ENNReal.toReal_nonneg.trans_lt h1
  refine lt_of_lt_of_le ((ENNReal.lt_ofReal_iff_toReal_lt hc').2 h1) (le_iSup_of_le q ?_)
  rw [ite_eq_left ⟨h0, (mass_mono h h2.le).trans_lt hr⟩]

theorem lt_gg {h : HField} {r : ℝ} (hr : ENNReal.ofReal r < gg γ h) : Mass γ h r < tgt γ h := by
  obtain ⟨q, hq⟩ := lt_iSup_iff.1 hr
  split_ifs at hq with h1
  · exact (mass_mono h ((ENNReal.ofReal_lt_ofReal_iff h1.1).1 hq).le).trans_lt h1.2
  · exact absurd hq not_lt_zero

theorem gg_dl_le (h : HField) {t : ℝ} (ht : 0 < t) : ENNReal.ofReal t * gg γ (dl γ t h) ≤ gg γ h := by
  unfold gg
  rw [ENNReal.mul_iSup]
  refine iSup_le fun q => ?_
  split_ifs with h1
  · rw [← ENNReal.ofReal_mul ht.le]
    refine le_gg ?_
    have := h1.2
    rwa [mass_dl h ht, tgt_dl h ht] at this
  · simp

theorem gg_dl (h : HField) {t : ℝ} (ht : 0 < t) : gg γ (dl γ t h) = ENNReal.ofReal t⁻¹ * gg γ h := by
  have hi := inv_pos.2 ht
  have e : dl γ t⁻¹ (dl γ t h) = h := by rw [dl_dl hi ht, mul_inv_cancel₀ ht.ne', dl_one]
  refine le_antisymm ?_ ?_
  · have h1 := mul_le_mul_right (gg_dl_le (γ := γ) h ht) (ENNReal.ofReal t⁻¹)
    rwa [← mul_assoc, ← ENNReal.ofReal_mul hi.le, inv_mul_cancel₀ ht.ne', ENNReal.ofReal_one, one_mul] at h1
  · have h1 := gg_dl_le (γ := γ) (dl γ t h) hi
    rwa [e] at h1

theorem measurable_gg (γ : ℝ) : Measurable (gg γ) := by
  refine Measurable.iSup fun q => Measurable.ite ?_ measurable_const measurable_const
  exact (MeasurableSet.const _).inter (measurableSet_lt ((measurable_mass γ).comp measurable_prodMk_right)
    (measurable_const.min ((measurable_tot γ).div_const 2)))

/-- The scale as a number. The gauge has a value if it is positive. -/
def sc (γ : ℝ) (h : HField) : ℝ := (gg γ h).toReal

theorem measurable_sc (γ : ℝ) : Measurable (sc γ) := (measurable_gg γ).ennreal_toReal

theorem sc_dl (h : HField) {t : ℝ} (ht : 0 < t) : sc γ (dl γ t h) = t⁻¹ * sc γ h := by
  unfold sc
  rw [gg_dl h ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_pos.2 ht).le]

theorem sc_pos_dl (h : HField) {t : ℝ} (ht : 0 < t) : 0 < sc γ (dl γ t h) ↔ 0 < sc γ h := by
  rw [sc_dl h ht]
  exact ⟨fun h' => pos_of_mul_pos_right h' (inv_pos.2 ht).le, fun h' => mul_pos (inv_pos.2 ht) h'⟩

/-- The field in the chart of its scale. -/
def nn (γ : ℝ) (h : HField) : HField := if 0 < sc γ h then dl γ (sc γ h) h else 0

/-- The area, `0` if there is no scale. -/
def ar (γ : ℝ) (h : HField) : ℝ≥0∞ := if 0 < sc γ h then Tot γ h else 0

theorem nn_dl (h : HField) {t : ℝ} (ht : 0 < t) : nn γ (dl γ t h) = nn γ h := by
  unfold nn
  by_cases h0 : 0 < sc γ h
  · rw [ite_eq_left h0, ite_eq_left ((sc_pos_dl h ht).2 h0), dl_dl ((sc_pos_dl h ht).2 h0) ht, sc_dl h ht, mul_inv_cancel_left₀ ht.ne']
  · rw [ite_eq_right h0, ite_eq_right fun h' => h0 ((sc_pos_dl h ht).1 h')]

theorem ar_dl (h : HField) {t : ℝ} (ht : 0 < t) : ar γ (dl γ t h) = ar γ h := by
  unfold ar
  simp only [sc_pos_dl h ht, tot_dl h ht]

theorem measurableSet_sc (γ : ℝ) : MeasurableSet {h : HField | 0 < sc γ h} := measurableSet_lt measurable_const (measurable_sc γ)

theorem measurable_ar (γ : ℝ) : Measurable (ar γ) := Measurable.ite (measurableSet_sc γ) (measurable_tot γ) measurable_const

theorem measurable_nn (γ : ℝ) : Measurable (nn γ) := by
  refine measurable_of_restrict_of_restrict_compl (measurableSet_sc γ) ?_ ?_
  · have h2 : Measurable fun h : {h : HField | 0 < sc γ h} => ((h : HField), (⟨sc γ h, h.2⟩ : Ioi (0 : ℝ))) :=
      measurable_subtype_coe.prodMk (Measurable.subtype_mk ((measurable_sc γ).comp measurable_subtype_coe))
    convert (measurable_dl γ).comp h2 using 1
    funext h
    exact ite_eq_left h.2
  · convert measurable_const (a := (0 : HField)) using 1
    funext h
    exact ite_eq_right h.2

theorem sc_of_ar {h : HField} (H : 0 < ar γ h) : 0 < sc γ h := by
  by_contra h0
  unfold ar at H
  rw [ite_eq_right h0] at H
  exact lt_irrefl _ H

/-! ## Fields with the rules of 3.1 -/

theorem area_pos {h : HField} (H : AreaReadings γ h) : 0 < qArea γ h univ :=
  (H.diffuse.2 _ Subset.rfl hWin.isOpen ⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp⟩).trans_le (measure_mono (subset_univ _))

theorem sc_pos {h : HField} (H : AreaReadings γ h) (hb : ∀ x, qArea γ h (Metric.ball 0 x) < ⊤) : 0 < sc γ h := by
  have ht : 0 < Tot γ h := by rw [tot_eq H]; exact area_pos H
  have ht1 : 0 < tgt γ h := lt_min one_pos (ENNReal.div_pos ht.ne' (by norm_num))
  have ht2 : tgt γ h < Tot γ h := by
    by_cases hT : Tot γ h = ⊤
    · rw [hT]; exact (min_le_left _ _).trans_lt ENNReal.one_lt_top
    · exact (min_le_right _ _).trans_lt (ENNReal.half_lt_self ht.ne' hT)
  refine ENNReal.toReal_pos ?_ ?_
  · -- small balls have little area
    have h1 : Tendsto (fun n : ℕ => qArea γ h (Metric.ball 0 (1 / ((n : ℝ) + 1)))) atTop (𝓝 (qArea γ h (⋂ n : ℕ, Metric.ball 0 (1 / ((n : ℝ) + 1))))) := by
      refine tendsto_measure_iInter_atTop (fun n => measurableSet_ball.nullMeasurableSet) (fun m n hmn => Metric.ball_subset_ball ?_) ⟨0, (hb _).ne⟩
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)
    have h2 : qArea γ h (⋂ n : ℕ, Metric.ball 0 (1 / ((n : ℝ) + 1))) = 0 := by
      refine measure_mono_null (fun z hz => ?_) (qArea_compl h)
      have h3 : ‖z‖ ≤ 0 := by
        refine le_of_forall_pos_lt_add fun ε hε => ?_
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        have := mem_iInter.1 hz n
        rw [mem_ball_zero_iff] at this
        linarith
      rw [norm_le_zero_iff.1 h3]
      show ¬ (0 : ℝ) < (0 : ℂ).im
      simp
    rw [h2] at h1
    obtain ⟨n, hn⟩ := (h1.eventually_lt_const ht1).exists
    rw [← mass_eq H] at hn
    exact ((ENNReal.ofReal_pos.2 (by positivity)).trans_le (le_gg hn)).ne'
  · have h1 : Tendsto (fun n : ℕ => qArea γ h (Metric.ball 0 (n : ℝ))) atTop (𝓝 (qArea γ h (⋃ n : ℕ, Metric.ball 0 (n : ℝ)))) :=
      tendsto_measure_iUnion_atTop fun m n hmn => Metric.ball_subset_ball (by exact_mod_cast hmn)
    rw [Metric.iUnion_ball_nat, ← tot_eq H] at h1
    obtain ⟨n, hn⟩ := (h1.eventually_const_lt ht2).exists
    rw [← mass_eq H] at hn
    have : gg γ h ≤ ENNReal.ofReal n := le_of_not_gt fun hlt => (lt_gg hlt).not_gt hn
    exact (this.trans_lt ENNReal.ofReal_lt_top).ne

theorem ar_eq {h : HField} (H : AreaReadings γ h) (hb : ∀ x, qArea γ h (Metric.ball 0 x) < ⊤) : ar γ h = qArea γ h univ := by
  unfold ar
  rw [ite_eq_left (sc_pos H hb), tot_eq H]

end MoT.S13R1
