import MoTWeld.BeadReadings
import MoTWeld.DiskLaw
import MoTWeld.LengthRatio
import MoTWeld.StripTranslation

/-!
# The jump measure of the two boundary lengths of a bead

`jumpLaw`: under the disk measure both lengths are positive, small jumps are integrable, the measure is homogeneous of degree `1 - 2W/γ²`, and it
charges every cone of directions of the open quadrant. The lengths are the bank lengths of a bead of `MoT`; the homogeneity comes from adding a
constant to the field, the small jumps from the tails of the length, the directions from `lengthRatio`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical ContDiff

namespace MoT.Weld.JumpLaw

open MoT.Anc

variable {γ c : ℝ}

/-- The two lengths of a bead. -/
def tot (γ : ℝ) (h : HField) : ℝ × ℝ := ((bankTotal γ h .left).toReal, (bankTotal γ h .right).toReal)

theorem measurable_tot (γ : ℝ) : Measurable (tot γ) :=
  (S04C1.measurable_bank γ .left).ennreal_toReal.prodMk (S04C1.measurable_bank γ .right).ennreal_toReal

theorem measurable_lens (hγ : γ ∈ Ioo 0 2) : Measurable (lens γ) := by
  obtain ⟨-, -, h1, -, -, -, -, h2⟩ := (n76_1 γ hγ).1
  have h : ∀ s, Measurable fun k : Fld quantumStrip => (stripLengthLimit γ (stripShore k s) univ).toReal := fun s =>
    ((Measure.measurable_coe MeasurableSet.univ).comp (h2.comp (h1 s))).ennreal_toReal
  exact (h .left).prodMk (h .right)

/-! ## Homogeneity -/

theorem bank_shift {h : HField} (H : LengthReadings γ h) (b : ℝ) (s : Side) :
    bankTotal γ (shift h b) s = ENNReal.ofReal (Real.exp (γ / 2 * b)) * bankTotal γ h s := by
  have h1 := H.add (fun _ => b) continuousOn_const
  rw [bankTotal_eq, bankTotal_eq, shift, h1, withDensity_apply _ (S04C1.ray_open s).measurableSet, setLIntegral_const]

theorem tot_shift {h : HField} (H : LengthReadings γ h) (b : ℝ) :
    tot γ (shift h b) = (Real.exp (γ / 2 * b) * (tot γ h).1, Real.exp (γ / 2 * b) * (tot γ h).2) := by
  unfold tot
  simp only [bank_shift H, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem scale_bead (hγ : γ ∈ Ioo 0 2) (hc : 0 < c) {t : ℝ} (ht : 0 < t) :
    ((beadMeasure γ c).map (tot γ)).map (fun z => (t * z.1, t * z.2)) = ENNReal.ofReal (t ^ (2 * c / γ)) • (beadMeasure γ c).map (tot γ) := by
  have h0 := hγ.1
  set b := 2 / γ * Real.log t with hb
  have eb : Real.exp (γ / 2 * b) = t := by
    rw [hb, show γ / 2 * (2 / γ * Real.log t) = Real.log t by field_simp, Real.exp_log ht]
  have ec : Real.exp (c * b) = t ^ (2 * c / γ) := by
    rw [Real.rpow_def_of_pos ht, hb]; congr 1; ring
  have ms : Measurable fun h : HField => shift h b := measurable_addF hWin fun _ => b
  have mt : Measurable fun z : ℝ × ℝ => (t * z.1, t * z.2) := by fun_prop
  rw [Measure.map_map mt (measurable_tot γ), ← ec, ← Measure.map_smul _ (measurable_tot γ).aemeasurable, ← (anc_4_text_beadSymm hγ hc).2.2.1 b,
    Measure.map_map (measurable_tot γ) ms]
  refine Measure.map_congr ?_
  filter_upwards [ae_good hγ hc] with h hh
  rw [Function.comp_apply, Function.comp_apply, tot_shift hh.1, eb]

/-! ## Small jumps -/

theorem small_bead (hγ : γ ∈ Ioo 0 2) (hc : 0 < c) (hc2 : c < γ / 2) :
    ∫⁻ z, ENNReal.ofReal (min 1 (z.1 + z.2)) ∂(beadMeasure γ c).map (tot γ) < ⊤ := by
  have h0 := hγ.1
  have hc3 : c < 2 / γ := hc2.trans (by rw [div_lt_div_iff₀ two_pos h0]; nlinarith [hγ.2])
  obtain ⟨K, -, hK, -, htail⟩ := (anc_4_text_tails hγ).2.1 c ⟨hc, hc3⟩
  have ha : 2 * c / γ < 1 := by rw [div_lt_one h0]; linarith
  have mX : Measurable fun h => min 1 ((tot γ h).1 + (tot γ h).2) :=
    measurable_const.min ((measurable_tot γ).fst.add (measurable_tot γ).snd)
  have mF : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (min 1 (z.1 + z.2)) := by fun_prop
  have h1 : ∀ h, 0 ≤ min 1 ((tot γ h).1 + (tot γ h).2) := fun h =>
    le_min zero_le_one (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  rw [lintegral_map mF (measurable_tot γ), lintegral_eq_lintegral_meas_lt _
    (Eventually.of_forall h1) mX.aemeasurable]
  have hle : ∀ t ∈ Ioi (0 : ℝ), beadMeasure γ c {h | t < min 1 ((tot γ h).1 + (tot γ h).2)} ≤
      (Ioo (0 : ℝ) 1).indicator (fun t => K * ENNReal.ofReal (t ^ (-(2 * c / γ)))) t := fun t ht => by
    by_cases h1 : t < 1
    · rw [indicator_of_mem (show t ∈ Ioo (0 : ℝ) 1 from ⟨ht, h1⟩), ← htail t ht]
      refine measure_mono fun h hh => ?_
      have h2 : t < (tot γ h).1 + (tot γ h).2 := (lt_min_iff.1 hh).2
      show ENNReal.ofReal t < _
      calc ENNReal.ofReal t < ENNReal.ofReal ((tot γ h).1 + (tot γ h).2) := (ENNReal.ofReal_lt_ofReal_iff (lt_trans ht h2)).2 h2
        _ ≤ ENNReal.ofReal (tot γ h).1 + ENNReal.ofReal (tot γ h).2 := ENNReal.ofReal_add_le
        _ ≤ _ := add_le_add ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le
    · have : {h | t < min 1 ((tot γ h).1 + (tot γ h).2)} = ∅ := by
        ext h
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun hh => h1 (lt_min_iff.1 hh).1
      rw [this, measure_empty]; exact zero_le
  refine (setLIntegral_mono' measurableSet_Ioi hle).trans_lt ?_
  refine (setLIntegral_le_lintegral _ _).trans_lt ?_
  rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul' _ _ hK.ne]
  refine ENNReal.mul_lt_top hK ?_
  have hi : IntegrableOn (fun t : ℝ => t ^ (-(2 * c / γ))) (Ioo 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).mono_set Ioo_subset_Ioc_self
  exact hi.lintegral_lt_top

/-! ## The jump measure -/

theorem jumps_bead (hγ : γ ∈ Ioo 0 2) (hc : 0 < c) (hc2 : c < γ / 2) {K : ℝ} (hK : 0 < K) :
    Jumps (2 * c / γ) (ENNReal.ofReal K • (beadMeasure γ c).map (tot γ)) := by
  have hK0 : ENNReal.ofReal K ≠ 0 := (ENNReal.ofReal_pos.2 hK).ne'
  refine ⟨?_, ?_, fun t ht => ?_, fun a b ha hab => ?_⟩
  · refine Measure.ae_smul_measure ?_ _
    have hS : MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} :=
      (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const measurable_snd)
    rw [ae_map_iff (measurable_tot γ).aemeasurable hS]
    filter_upwards [ae_good hγ hc] with h hh
    exact ⟨ENNReal.toReal_pos (hh.2 _).1.ne' (hh.2 _).2.ne, ENNReal.toReal_pos (hh.2 _).1.ne' (hh.2 _).2.ne⟩
  · rw [lintegral_smul_measure]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (small_bead hγ hc hc2)
  · have mt : Measurable fun z : ℝ × ℝ => (t * z.1, t * z.2) := by fun_prop
    rw [Measure.map_smul _ mt.aemeasurable, scale_bead hγ hc ht, smul_comm]
  · have hb := ha.trans hab
    have hS : MeasurableSet {z : ℝ × ℝ | a * z.2 < z.1 ∧ z.1 < b * z.2} :=
      (measurableSet_lt (measurable_snd.const_mul a) measurable_fst).inter (measurableSet_lt measurable_fst (measurable_snd.const_mul b))
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_tot γ) hS]
    refine ENNReal.mul_pos hK0 (ne_of_gt ((lengthRatio γ hγ c hc a b ha hab).trans_le (measure_mono_ae ?_)))
    filter_upwards [ae_good hγ hc] with h hh hr
    have hr : rat γ a b h := hr
    have er := (ENNReal.ofReal_toReal (hh.2 .right).2.ne).symm
    have el := (ENNReal.ofReal_toReal (hh.2 .left).2.ne).symm
    have pr := ENNReal.toReal_pos (hh.2 .right).1.ne' (hh.2 .right).2.ne
    have pl := ENNReal.toReal_pos (hh.2 .left).1.ne' (hh.2 .left).2.ne
    unfold rat at hr
    rw [er, el, (ofReal_iff ha pr pl).1, (ofReal_iff hb pr pl).2] at hr
    exact hr

/-- The two lengths of the disk are those of the bead. -/
theorem lens_law {W : ℝ} {N : Measure (Fld quantumStrip)} (hr : Rng γ W) (hN : diskHeightLaw γ W N) :
    N.map (lens γ) = ENNReal.ofReal (γ / (2 * dr γ W)) • (beadMeasure γ (dr γ W)).map (tot γ) := by
  obtain ⟨-, mc, -, h4⟩ := Disk.diskLaw γ W hr
  have m1 : Measurable fun h : HField => centerDiskAtMedian γ (chg γ quantumStrip Complex.exp h) := mc.comp (measurable_chg γ conf_exp)
  rw [(h4 N).1 hN, Measure.map_smul _ (measurable_lens hr.1).aemeasurable, Measure.map_map (measurable_lens hr.1) m1]
  congr 1
  refine Measure.map_congr ?_
  filter_upwards [Readings.beadReadings γ hr.1 (dr γ W) (diskDrift_pos hr.1 hr.2)] with h hh
  have key : ∀ s, stripLengthLimit γ (stripShore (chg γ quantumStrip Complex.exp h) s) univ = bankTotal γ h s := fun s => by
    have me : Measurable fun y : ℝ => Real.exp (s.sign * y) := by fun_prop
    have h1 := congrArg (fun μ : Measure ℝ => μ univ) (hh.2.1 s)
    simp only [Measure.map_apply me MeasurableSet.univ, preimage_univ] at h1
    exact h1
  show lens γ (centerDiskAtMedian γ _) = tot γ h
  rw [lens_center]
  unfold lens tot
  rw [key, key]

/-- **The jump measure of the two lengths** is homogeneous with the index `1 - 2W/γ²`, integrates small jumps, and charges every cone of
directions. -/
theorem jumpLaw :
    ∀ (γ W : ℝ) (N : Measure (Fld quantumStrip)), Rng γ W → diskHeightLaw γ W N →
    Jumps (1 - 2 * W / γ ^ 2) (N.map (lens γ)) := by
  intro γ W N hr hN
  have h0 := hr.1.1
  have hc : 0 < dr γ W := diskDrift_pos hr.1 hr.2
  have e : 1 - 2 * W / γ ^ 2 = 2 * dr γ W / γ := by unfold dr; field_simp
  rw [lens_law hr hN, e]
  exact jumps_bead hr.1 hc (diskDrift_lt hr.1 hr.2) (by positivity)

end MoT.Weld.JumpLaw
