import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.S25FieldsData
import IGBlueprint.Lib.N21_2FinReflA
import IGBlueprint.Lib.N22_1FinLocalB
import LQGMetric.Field.CircleAvgRate

/-!
# Node 25.7: the inversion `z ↦ R / z` and the plane field

The inversion carries `{|z| > R}` to the punctured unit disk. Tests are pushed by the area
Jacobian. On tests of mass zero the logarithmic covariance is unchanged (`planeCov_push`), so the
plane field modulo `r` outside the disk of radius `R` is the image, by one measurable map `back`,
of the plane field in the unit disk (`plane_side`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N25_7Fin

open N21_2Fin

/-- The inversion with scale `R`. -/
def flip (R : ℝ) (z : ℂ) : ℂ := (R : ℂ) * z⁻¹

theorem flip_ne {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : z ≠ 0) : flip R z ≠ 0 :=
  mul_ne_zero (by exact_mod_cast hR.ne') (inv_ne_zero hz)

theorem flip_flip {R : ℝ} (hR : 0 < R) (z : ℂ) : flip R (flip R z) = z := by
  have h : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  unfold flip
  rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

theorem flip_diff {R : ℝ} {A : Set ℂ} (h0 : (0 : ℂ) ∉ A) : DifferentiableOn ℂ (flip R) A :=
  fun _ hz => ((differentiableAt_inv (fun h => h0 (h ▸ hz))).const_mul _).differentiableWithinAt

theorem flip_inj {R : ℝ} (hR : 0 < R) (A : Set ℂ) : InjOn (flip R) A := fun x _ y _ h => by
  rw [← flip_flip hR x, h, flip_flip hR]

theorem norm_flip {R : ℝ} (hR : 0 < R) (z : ℂ) : ‖flip R z‖ = R / ‖z‖ := by
  unfold flip
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le, div_eq_mul_inv]

theorem flip_sub {R : ℝ} {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    flip R z - flip R w = (R : ℂ) * (w - z) * z⁻¹ * w⁻¹ := by
  unfold flip; field_simp

theorem log_flip_sub {R : ℝ} (hR : 0 < R) {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h : w ≠ z) :
    Real.log ‖flip R z - flip R w‖ =
      Real.log ‖z - w‖ + Real.log R - Real.log ‖z‖ - Real.log ‖w‖ := by
  have h1 : ‖w - z‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h)
  have h2 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have h3 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  rw [flip_sub hz hw, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hR.le, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul hR.ne' h1, Real.log_inv,
    Real.log_inv, norm_sub_rev w z]
  ring

theorem integral_add_int {f g : ℂ → ℝ} (hg : Integrable g) (h0 : ∫ z, g z = 0) :
    ∫ z, (f z + g z) = ∫ z, f z := by
  by_cases hf : Integrable f
  · rw [integral_add hf hg, h0, add_zero]
  · have hn : ¬ Integrable (fun w => f w + g w) := fun h => hf (by
      simpa [Pi.sub_def, Pi.add_def] using h.sub hg)
    exact (integral_undef hn).trans (integral_undef hf).symm

/-- **The logarithmic covariance on tests of mass zero is invariant under the inversion.** -/
theorem planeCov_push {R : ℝ} (hR : 0 < R) {V U : Window} (h0 : (0 : ℂ) ∉ points V)
    (hU : MapsTo (flip R) (points V) (points U)) {φ : Test V} {ψ : Test U}
    (h : IsPush (flip R) V φ ψ) (hm : mass φ = 0) :
    (∫ z, ∫ w, -Real.log ‖z - w‖ * ψ z * ψ w) = ∫ z, ∫ w, -Real.log ‖z - w‖ * φ z * φ w := by
  have hd := flip_diff (R := R) h0
  have hi := flip_inj hR (points V)
  have hz0 : ∀ z, φ z ≠ 0 → z ≠ 0 := fun z hz h' => h0 (by
    rw [← h']; exact φ.tsupport_subset (subset_tsupport _ hz))
  let P : ℂ → ℝ := fun z => ∫ w, -Real.log ‖z - w‖ * φ w
  let Q : ℂ → ℝ := fun z => ∫ w, -Real.log ‖z - w‖ * ψ w
  let c : ℝ := ∫ w, Real.log ‖w‖ * φ w
  have hφi : Integrable (φ : ℂ → ℝ) := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hφ0 : ∫ w, φ w = 0 := hm
  have hli : Integrable fun w => Real.log ‖w‖ * φ w := by
    refine integrable_mul_test (V := V) (g := fun w => Real.log ‖w‖) (fun w hw => ?_) φ
    exact ((Real.continuousAt_log (norm_ne_zero_iff.2 fun h' => h0 (h' ▸ hw))).comp
      continuous_norm.continuousAt).continuousWithinAt
  have hQ : ∀ z, z ≠ 0 → Q (flip R z) = P z + c := fun z hz => by
    have e1 : Q (flip R z) = ∫ w, -Real.log ‖flip R z - flip R w‖ * φ w :=
      h.integral hd hi hU fun w => -Real.log ‖flip R z - w‖
    have e2 : ∫ w, -Real.log ‖flip R z - flip R w‖ * φ w =
        ∫ w, (-Real.log ‖z - w‖ * φ w + Real.log ‖w‖ * φ w) +
          (Real.log ‖z‖ - Real.log R) * φ w := by
      refine integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume z] with w hw
      by_cases hφw : φ w = 0
      · simp [hφw]
      · rw [log_flip_sub hR hz (hz0 w hφw) hw]; ring
    rw [e1, e2, integral_add_int (hφi.const_mul _) (by rw [integral_const_mul, hφ0, mul_zero])]
    exact integral_add (LQGMetric.CircleAvg.integrable_log_mul_test (liftTest φ) z) hli
  have e : ∀ (g : ℂ → ℝ) (F : ℂ → ℝ), (∀ z, F z = ∫ w, -Real.log ‖z - w‖ * g w) →
      (∫ z, ∫ w, -Real.log ‖z - w‖ * g z * g w) = ∫ z, F z * g z := fun g F hF => by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show (∫ w, -Real.log ‖z - w‖ * g z * g w) = F z * g z
    rw [hF, ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun w => mul_right_comm _ _ _)
  rw [e ψ Q fun _ => rfl, e φ P fun _ => rfl, h.integral hd hi hU Q]
  have e3 : (fun z => Q (flip R z) * φ z) = fun z => P z * φ z + c * φ z := by
    funext z
    by_cases hφz : φ z = 0
    · simp [hφz]
    · rw [hQ z (hz0 z hφz)]; ring
  rw [e3]
  exact integral_add_int (hφi.const_mul _) (by rw [integral_const_mul, hφ0, mul_zero])

/-! ### Reading the field outside a disk from the field in the unit disk -/

theorem points_remote (R : ℝ) : points (remote R) = {z : ℂ | R < ‖z‖} :=
  (isOpen_lt continuous_const continuous_norm).interior_eq

theorem points_unit : points (ballWin 0 1) = Metric.ball (0 : ℂ) 1 := Metric.isOpen_ball.interior_eq

theorem zero_notMem_remote {R : ℝ} (hR : 0 < R) : (0 : ℂ) ∉ points (remote R) := fun h => by
  rw [points_remote] at h
  have : R < ‖(0 : ℂ)‖ := h
  rw [norm_zero] at this; linarith

theorem remote_ne (R : ℝ) : (points (remote R)).Nonempty := by
  refine ⟨((|R| + 1 : ℝ) : ℂ), ?_⟩
  rw [points_remote]
  show R < ‖_‖
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  linarith [le_abs_self R]

theorem flip_maps {R : ℝ} (hR : 0 < R) :
    MapsTo (flip R) (points (remote R)) (points (ballWin 0 1)) := fun z hz => by
  rw [points_remote] at hz
  have hz' : R < ‖z‖ := hz
  rw [points_unit, mem_ball_zero_iff, norm_flip hR, div_lt_one (hR.trans hz')]
  exact hz'

/-- The field outside the disk of radius `R`, read from a field in the unit disk. -/
def back (r R : ℝ) (h : Fld (ballWin 0 1)) : ModField (remote R) r :=
  reduceField r (pullAdd (remote R) (flip R) (fun _ => 0) h)

theorem measurable_back (r : ℝ) {R : ℝ} (hR : 0 < R) : Measurable (back r R) := by
  refine (measurable_reduce r).comp (LQGMetric.measurable_distOn_iff.2 fun φ => ?_)
  obtain ⟨P, -, hP⟩ := pullAdd_formula (flip_diff (zero_notMem_remote hR)) (flip_inj hR _)
    (flip_maps hR)
  have e : (fun h : Fld (ballWin 0 1) => pullAdd (remote R) (flip R) (fun _ => 0) h φ) =
      fun h => h (P φ) := funext fun h => by
    rw [hP _ continuousOn_const h φ]; simp
  rw [e]
  exact LQGMetric.measurable_distOn_apply (P φ)

/-- The characters of the field read back. -/
theorem back_char {r R : ℝ} (hr : 0 < r) (hR : 0 < R) {φ : Test (remote R)} (hφ : resonant r φ) :
    ∃ ψ : Test (ballWin 0 1), IsPush (flip R) (remote R) φ ψ ∧
      tsupport (ψ : ℂ → ℝ) ⊆ flip R '' tsupport (φ : ℂ → ℝ) ∧ mass ψ = mass φ ∧ resonant r ψ ∧
      ∀ h, (back r R h).character φ = cis (h ψ) := by
  have : Fact (points (remote R)).Nonempty := ⟨remote_ne R⟩
  have hd := flip_diff (R := R) (zero_notMem_remote hR)
  have hi := flip_inj hR (points (remote R))
  obtain ⟨ψ, hψ, hs⟩ := exists_push hd hi (flip_maps hR) φ
  have hm := hψ.mass hd hi (flip_maps hR)
  refine ⟨ψ, hψ, hs, hm, ?_, fun h => ?_⟩
  · obtain ⟨n, hn⟩ := hφ
    exact ⟨n, by rw [hm, hn]⟩
  · unfold back
    rw [character_reduce hr hφ, hψ.apply hd hi (flip_maps hR) continuousOn_const h]
    simp

/-- A resonant character of the part of a field in a window. -/
theorem part_char {r : ℝ} (hr : 0 < r) {O : Window} (hO : (points O).Nonempty) {φ : Test O}
    (hφ : resonant r φ) (x : WPField r) : (x.part O).character φ = x.character (liftTest φ) := by
  have : Fact (points O).Nonempty := ⟨hO⟩
  unfold ModField.part
  rw [character_reduce hr hφ, restrict_eval le_top x.rep φ (liftTest φ) rfl]
  rfl

theorem measurable_part {r : ℝ} (hr : 0 < r) (O : Window) :
    Measurable fun x : WPField r => x.part O :=
  (measurable_reduce r).comp ((N25_2.measurable_restrictField le_top).comp (N21_2.measurable_rep hr))

/-- The gauge of the plane does not change resonant characters. -/
theorem localize_char {r : ℝ} (hr : 0 < r) {U V : Window} (hV : (points V).Nonempty) (hVU : V ≤ U)
    {ψ : Test V} (hψ : resonant r ψ) (h : Fld U) {ψ' : Test U} (e : (ψ' : ℂ → ℝ) = ψ) :
    cis ((Gauge.turns r).localize V h ψ) = cis (h ψ') := by
  have : Fact (points V).Nonempty := ⟨hV⟩
  rw [← restrict_eval hVU h ψ ψ' e]
  exact character_reduce hr hψ _

/-- **The plane field outside a disk is the plane field in the unit disk read back.** -/
theorem plane_side {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    (wpField r).map (fun x => x.part (remote R)) =
      ((Gauge.turns r).planeLaw (ballWin 0 1)).map (back r R) := by
  have hne : (points (ballWin 0 1)).Nonempty := ⟨0, by rw [points_unit]; exact Metric.mem_ball_self one_pos⟩
  have : Fact (points (remote R)).Nonempty := ⟨remote_ne R⟩
  have hW := N22_1Fin.isWPField_wpField hr
  have hP := hW.1
  have hloc : Measurable fun x : WPField r => (Gauge.turns r).localize (ballWin 0 1) x.rep :=
    (N25_2Pin.measurable_pin hne (show (Gauge.turns r).plane from hr)).comp
      ((N25_2.measurable_restrictField le_top).comp (N21_2.measurable_rep hr))
  have hb := measurable_back r hR
  have hp := measurable_part hr (remote R)
  have h1 := (Measure.isProbabilityMeasure_map_iff (μ := wpField r) hp.aemeasurable).2 hP
  have e1 : ((Gauge.turns r).planeLaw (ballWin 0 1)).map (back r R) =
      (wpField r).map fun x => back r R ((Gauge.turns r).localize (ballWin 0 1) x.rep) :=
    Measure.map_map hb hloc
  rw [e1]
  have hbl : Measurable fun x : WPField r =>
      back r R ((Gauge.turns r).localize (ballWin 0 1) x.rep) := hb.comp hloc
  have h2 := (Measure.isProbabilityMeasure_map_iff (μ := wpField r) hbl.aemeasurable).2 hP
  refine finite_law hr fun φ hφ => ?_
  obtain ⟨ψ, hψ, -, hm, hψr, hc⟩ := back_char hr hR hφ
  rw [integral_map hp.aemeasurable (measurable_character hr hφ).aestronglyMeasurable,
    integral_map (f := fun y : ModField (remote R) r => y.character φ) hbl.aemeasurable
      (measurable_character hr hφ).aestronglyMeasurable]
  have e2 : ∀ x : WPField r, (back r R ((Gauge.turns r).localize (ballWin 0 1) x.rep)).character φ =
      x.character (liftTest ψ) := fun x => by
    rw [hc, localize_char hr hne le_top hψr x.rep (ψ' := liftTest ψ) rfl]
    rfl
  simp only [e2, part_char hr (remote_ne R) hφ]
  rw [hW.2 (liftTest φ) hφ, hW.2 (liftTest ψ) hψr, mass_liftTest, mass_liftTest, hm]
  split_ifs with h0
  · have := planeCov_push hR (zero_notMem_remote hR) (flip_maps hR) hψ h0
    exact congrArg (charGaussian 0) this.symm
  · rfl

end IGBlueprint.Lib.N25_7Fin
