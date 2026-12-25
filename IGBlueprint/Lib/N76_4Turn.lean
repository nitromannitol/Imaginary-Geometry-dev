import IGBlueprint.Lib.N76_4Reverse
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.GaMarkov79
import IGBlueprint.Lib.N76_1ScalarReadings

/-! Node 76.4, turning a bead by the point reflection of the strip: how the turned field reads a
test function, and the invariance of the lateral field law. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N76_4Turn

open IGBlueprint.Lib.N76_4

theorem deriv_reflectC (z : ℂ) : deriv reflectC z = -1 := by
  unfold reflectC
  rw [deriv_const_sub, deriv_id'']

theorem im_reflectC (z : ℂ) : (reflectC z).im = π - z.im := by simp [reflectC]

theorem re_reflectC (z : ℂ) : (reflectC z).re = -z.re := by simp [reflectC]

theorem reflectC_mem_iff (z : ℂ) :
    reflectC z ∈ points quantumStrip ↔ z ∈ points quantumStrip :=
  ⟨fun h => by simpa only [reflectC_reflectC] using reflectC_mapsTo h,
    fun h => reflectC_mapsTo h⟩

/-- The turned field reads a test function through the reflected test function. -/
theorem turn_test :
    ∃ Q : Test quantumStrip → Test quantumStrip,
      (∀ φ z, Q φ z = φ (reflectC z)) ∧
      (∀ (h : Fld quantumStrip) φ, stripShore h .left φ = h (Q φ)) ∧
      ∀ (a : ℂ → ℝ) (φ : Test quantumStrip),
        ∫ y, a y * Q φ y = ∫ z, a (reflectC z) * φ z := by
  have hd : DifferentiableOn ℂ reflectC (points quantumStrip) := by
    unfold reflectC
    fun_prop
  have hi : InjOn reflectC (points quantumStrip) := fun a _ b _ h => by
    have := congrArg reflectC h
    rwa [reflectC_reflectC, reflectC_reflectC] at this
  obtain ⟨Q, hs, happ, hint, hj⟩ := N4_6FieldCompose.pullAdd_rule (U := quantumStrip)
    (V := quantumStrip) (f := reflectC) (b := fun _ => 0) hd hi reflectC_mapsTo continuousOn_const
  refine ⟨Q, fun φ z => ?_, fun h φ => ?_, hint⟩
  · by_cases hz : z ∈ points quantumStrip
    · have h1 := hj φ (reflectC z) (reflectC_mapsTo hz)
      rwa [reflectC_reflectC, deriv_reflectC, norm_neg, norm_one, one_pow, mul_one] at h1
    · have h1 : z ∉ tsupport (Q φ) := fun h => by
        obtain ⟨w, hw, rfl⟩ := hs φ h
        exact hz (reflectC_mapsTo hw)
      have h2 : reflectC z ∉ tsupport φ := fun h =>
        hz ((reflectC_mem_iff z).1 (φ.tsupport_subset h))
      rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2]
  · change pullAdd quantumStrip reflectC (fun _ => 0) h φ = _
    rw [happ h φ]
    simp

theorem measurable_turn : Measurable fun h : Fld quantumStrip => stripShore h .left :=
  IGBlueprint.Lib.N76_1Readings.measurable_stripShore .left

theorem integral_reflectC (F : ℂ → ℝ) : ∫ z, F (reflectC z) = ∫ z, F z :=
  integral_sub_left_eq_self F volume ((π : ℂ) * Complex.I)

theorem norm_one_sub_cis_neg (r t : ℝ) : ‖1 - (r : ℂ) * cis (-t)‖ = ‖1 - (r : ℂ) * cis t‖ := by
  have h : (starRingEnd ℂ) (1 - (r : ℂ) * cis t) = 1 - (r : ℂ) * cis (-t) := by
    rw [map_sub, map_one, map_mul, Complex.conj_ofReal]
    unfold cis
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 3
    push_cast
    ring
  rw [← h, Complex.norm_conj]

theorem lateralKernel_turn (z w : ℂ) :
    lateralKernel π false (reflectC z) (reflectC w) = lateralKernel π false z w := by
  have ha : π / π = (1 : ℝ) := div_self Real.pi_ne_zero
  have h1 : |(reflectC z).re - (reflectC w).re| = |z.re - w.re| := by
    rw [re_reflectC, re_reflectC, neg_sub_neg, abs_sub_comm]
  have h2 : (reflectC z).im - (reflectC w).im = -(z.im - w.im) := by
    rw [im_reflectC, im_reflectC]
    ring
  have h3 : (reflectC z).im + (reflectC w).im = -(z.im + w.im) + 2 * π := by
    rw [im_reflectC, im_reflectC]
    ring
  have h4 : ∀ t : ℝ, cis (t + 2 * π) = cis t := by
    intro t
    unfold cis
    rw [Complex.ofReal_add, add_mul,
      show ((2 * π : ℝ) : ℂ) * Complex.I = 2 * (π : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [lateralKernel, Bool.false_eq_true, if_false, ha, one_mul, h1, h2, h3, h4,
    norm_one_sub_cis_neg]

/-- The lateral field on the strip has the same law after turning. -/
theorem lateral_turn (G : Measure (Fld quantumStrip)) (hG : LateralLaw quantumStrip π false G) :
    G.map (fun h => stripShore h .left) = G := by
  obtain ⟨Q, hQ, happ, -⟩ := turn_test
  haveI := hG.1
  haveI : IsProbabilityMeasure (G.map fun h => stripShore h .left) :=
    ⟨by rw [Measure.map_apply measurable_turn MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine IGBlueprint.QMarkov.law_ext quantumStrip _ _ fun c _ => ?_
  generalize asTest quantumStrip (IGBlueprint.QMarkov.comb c) = φ
  have hm : Measurable fun k : Fld quantumStrip => cis (k φ) :=
    IGBlueprint.QMarkov.measurable_cis_apply φ
  rw [integral_map measurable_turn.aemeasurable hm.aestronglyMeasurable]
  simp only [happ]
  rw [hG.2 (Q φ), hG.2 φ]
  congr 1
  calc ∫ z, ∫ w, lateralKernel π false z w * Q φ z * Q φ w
      = ∫ z, ∫ w, lateralKernel π false z w * φ (reflectC z) * φ (reflectC w) := by
        simp only [hQ]
    _ = ∫ z, ∫ w, lateralKernel π false (reflectC z) (reflectC w) * φ (reflectC z) *
          φ (reflectC w) := by simp only [lateralKernel_turn]
    _ = ∫ z, ∫ w, lateralKernel π false (reflectC z) w * φ (reflectC z) * φ w :=
        integral_congr_ae (ae_of_all _ fun z =>
          integral_reflectC fun w => lateralKernel π false (reflectC z) w * φ (reflectC z) * φ w)
    _ = ∫ z, ∫ w, lateralKernel π false z w * φ z * φ w :=
        integral_reflectC fun z => ∫ w, lateralKernel π false z w * φ z * φ w

end IGBlueprint.Lib.N76_4Turn
