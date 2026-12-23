import IGBlueprint.Lib.N80_3FinRibPts
import IGBlueprint.Lib.N31_1FinN2Mo

/-!
# Node 80.3, part `RibbonStep`: elementary facts on the tube and on the cost
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_3Fin

open IGBlueprint IGBlueprint.Lib LQGMetric N31_1Fin

theorem isOpen_tube (m w : ℝ) : IsOpen (tube m w) := by
  have h1 : IsOpen {z : ℂ | z.re ∈ Ioo 0 1} := isOpen_Ioo.preimage Complex.continuous_re
  have h2 : IsOpen {z : ℂ | |z.im - m * z.re| < w} := isOpen_lt (by fun_prop) continuous_const
  exact h1.inter h2

theorem tube_coe (m w : ℝ) : ((tubeW m w : Window) : Set ℂ) = tube m w := (isOpen_tube m w).interior_eq

theorem points_tube (m w : ℝ) : points (tubeW m w) = tube m w := tube_coe m w

theorem tube_mono {m w w' : ℝ} (h : w ≤ w') : tube m w ⊆ tube m w' := fun _ hz => ⟨hz.1, hz.2.trans_le h⟩

theorem tube_le {m w w' : ℝ} (h : w ≤ w') : tubeW m w ≤ tubeW m w' := by
  intro z hz
  rw [← SetLike.mem_coe, tube_coe] at hz ⊢
  exact tube_mono h hz

theorem tube_bounded (m w : ℝ) : Bornology.IsBounded (tube m w) := by
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := 1 + (w + |m|))).subset fun z hz => ?_
  rw [mem_closedBall_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add ?_ ?_)
  · rw [abs_of_pos hz.1.1]; exact hz.1.2.le
  · have h1 : |m * z.re| ≤ |m| := by
      rw [abs_mul, abs_of_pos hz.1.1]; exact mul_le_of_le_one_right (abs_nonneg _) hz.1.2.le
    have h2 := abs_add_le (z.im - m * z.re) (m * z.re)
    rw [sub_add_cancel] at h2
    linarith [hz.2]

theorem tube_adm (m w : ℝ) : ZBAdmissible (tubeW m w) := zbAdmissible_of_isBounded (by rw [tube_coe]; exact tube_bounded m w)

theorem tube_nonempty (m : ℝ) {w : ℝ} (hw : 0 < w) : (points (tubeW m w)).Nonempty := by
  refine ⟨⟨1 / 2, m / 2⟩, ?_⟩
  rw [points_tube]
  exact ⟨by norm_num, by show |m / 2 - m * (1 / 2)| < w; rw [show m / 2 - m * (1 / 2) = 0 by ring, abs_zero]; exact hw⟩

theorem tube_vol (m w : ℝ) : volume (tube m w) ≠ ⊤ := (tube_bounded m w).measure_lt_top.ne

theorem depth_pos {m w : ℝ} {z : ℂ} (hz : z ∈ tube m w) : 0 < depth z := lt_min hz.1.1 (by linarith [hz.1.2])

theorem harm_cont {U : Set ℂ} {k : ℂ → ℝ} (hk : Harmonic U k) : ContinuousOn k U := fun x hx => (hk x hx).1.continuousAt.continuousWithinAt

theorem measurable_depth : Measurable depth := Complex.measurable_re.min (measurable_const.sub Complex.measurable_re)

theorem cost_add {m w : ℝ} {a b : ℂ → ℝ} (ha : ContinuousOn a (tube m w)) : cost m w (fun z => a z + b z) ≤ 2 * cost m w a + 2 * cost m w b := by
  have hm : AEMeasurable (fun z => ENNReal.ofReal (a z ^ 2 / depth z ^ 2)) (volume.restrict (tube m w)) :=
    (((ha.aemeasurable (isOpen_tube m w).measurableSet).pow_const 2).div (measurable_depth.pow_const 2).aemeasurable).ennreal_ofReal
  unfold cost
  rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp), ← lintegral_add_left' (hm.const_mul 2)]
  refine lintegral_mono fun z => ?_
  beta_reduce
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  gcongr
  nlinarith [sq_nonneg (a z - b z)]

/-- A function of the size of the depth has finite cost. -/
theorem cost_le {m w D : ℝ} {v : ℂ → ℝ} (h : ∀ z ∈ tube m w, |v z| ≤ D * depth z) :
    cost m w v ≤ ENNReal.ofReal (D ^ 2 * (volume (tube m w)).toReal) := by
  calc cost m w v ≤ ∫⁻ _ in tube m w, ENNReal.ofReal (D ^ 2) := by
        refine setLIntegral_mono' (isOpen_tube m w).measurableSet fun z hz => ENNReal.ofReal_le_ofReal ?_
        have h1 := depth_pos hz
        rw [div_le_iff₀ (by positivity), ← mul_pow, ← sq_abs (v z)]
        exact pow_le_pow_left₀ (abs_nonneg _) (h z hz) 2
    _ = _ := by rw [setLIntegral_const, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal (tube_vol m w)]

theorem tube_prob (m w : ℝ) : IsProbabilityMeasure (gffLaw (tubeW m w) fun _ => 0) :=
  N25_2.isProbabilityMeasure_gffLaw (tube_adm m w) (m := fun _ => 0) locallyIntegrableOn_zero

theorem meas_restr {m w w' : ℝ} (h : w ≤ w') : Measurable (restrictField (tubeW m w) : Fld (tubeW m w') → Fld (tubeW m w)) :=
  N25_2.measurable_restrictField (tube_le h)

/-- The reference law of an event of the smaller tube, from the centred field. -/
theorem ref_eq {m w w' : ℝ} (h : w ≤ w') {r : ℂ → ℝ} (hr : ContinuousOn r (tube m w')) {E : Set (Fld (tubeW m w))} (hE : MeasurableSet E) :
    gffLaw (tubeW m w') r (restrictField (tubeW m w) ⁻¹' E) =
      gffLaw (tubeW m w') (fun _ => 0) {T | restrictField (tubeW m w) T + regular (tubeW m w) r ∈ E} := by
  have hr' : ContinuousOn r (points (tubeW m w')) := by rwa [points_tube]
  rw [← law_add (tube_adm m w') hr', Measure.map_apply (N25_2.measurable_add_fld _) (meas_restr h hE)]
  congr 1
  ext T
  show restrictField (tubeW m w) (T + regular (tubeW m w') r) ∈ E ↔ _
  rw [restr_add (tube_le h), restr_reg (tube_le h) hr']
  rfl

end IGBlueprint.Lib.N80_3Fin
