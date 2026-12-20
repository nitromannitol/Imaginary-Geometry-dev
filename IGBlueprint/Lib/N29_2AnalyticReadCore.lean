import IGBlueprint.Lib.N21_3Meas
import IGBlueprint.Lib.N29_1ArgExp
import IGBlueprint.Lib.N21_3ExtLog

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Metric Set Topology

namespace IGBlueprint.Lib.N29_2

open IGBlueprint

/-- A single Borel readout of the complex derivative at a fixed point. -/
def derivativeRead (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  limUnder atTop fun n : ℕ => (n : ℂ) * (f (z + (n : ℂ)⁻¹) - f z)

theorem measurable_derivativeRead (z : ℂ) : Measurable fun f : ℂ → ℂ => derivativeRead f z := by
  have h (n : ℕ) : Measurable fun f : ℂ → ℂ => (n : ℂ) * (f (z + (n : ℂ)⁻¹) - f z) :=
    ((measurable_pi_apply (z + (n : ℂ)⁻¹)).sub (measurable_pi_apply z)).const_mul _
  exact (StronglyMeasurable.limUnder fun n => (h n).stronglyMeasurable).measurable

theorem derivativeRead_eq {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    derivativeRead f z = deriv f z := by
  have hn : Tendsto (fun n : ℕ => ‖(n : ℂ)‖) atTop atTop := by
    simpa only [Complex.norm_natCast] using (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [derivativeRead, smul_eq_mul] using (hf.hasDerivAt.hasFDerivAt.lim (1 : ℂ) hn).limUnder_eq

private def segmentPoint (z : ℂ) (t : ℝ) : ℂ := max 0 (min t 1) • z

private theorem segmentPoint_mem {z : ℂ} (hz : z ∈ D) (t : ℝ) : segmentPoint z t ∈ D := by
  refine mem_ball_zero_iff.2 ?_
  rw [segmentPoint, norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact (mul_le_of_le_one_left (norm_nonneg z) (max_le (by norm_num) (min_le_right _ _))).trans_lt
    (mem_ball_zero_iff.1 hz)

/-- The logarithm based at zero, observed along the line segment inside the disk. -/
def normalizedLogRead (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (Real.log ‖f z‖ : ℂ) + (N21_3.liftInc (fun t =>
    f (segmentPoint z t) / (‖f (segmentPoint z t)‖ : ℂ)) 0 1 : ℂ) * Complex.I

theorem measurable_normalizedLogRead (z : ℂ) : Measurable fun f : ℂ → ℂ => normalizedLogRead f z := by
  let P := fun (f : ℂ → ℂ) (t : ℝ) =>
    (f (segmentPoint z t) / (‖f (segmentPoint z t)‖ : ℂ), (0 : ℂ))
  have hP : Measurable P := Measurable.of_eval fun t => by
    have hm : Measurable fun f : ℂ → ℂ => f (segmentPoint z t) := measurable_pi_apply _
    exact (hm.div (Complex.continuous_ofReal.measurable.comp hm.norm)).prodMk measurable_const
  have hr := Real.measurable_log.comp ((measurable_pi_apply z : Measurable fun f : ℂ → ℂ => f z).norm)
  exact (Complex.continuous_ofReal.measurable.comp hr).add
    ((Complex.continuous_ofReal.measurable.comp ((N21_3.measurable_liftInc 0 1).comp hP)).mul_const _)

/-- The normalized logarithm readout remains Borel at a varying point of the disk. -/
theorem measurable_normalizedLogRead_of_family {Ω : Type} [MeasurableSpace Ω]
    {f : Ω → ℂ → ℂ} (hf : Measurable fun p : Ω × D => f p.1 p.2)
    {z : Ω → D} (hz : Measurable z) :
    Measurable fun ω => normalizedLogRead (f ω) (z ω) := by
  let P := fun (ω : Ω) (t : ℝ) => (f ω (segmentPoint (z ω) t) /
    (‖f ω (segmentPoint (z ω) t)‖ : ℂ), (0 : ℂ))
  have hP : Measurable P := Measurable.of_eval fun t => by
    have harg : Measurable fun ω => (⟨segmentPoint (z ω) t, segmentPoint_mem (z ω).2 t⟩ : D) :=
      ((measurable_subtype_coe.comp hz).const_smul (max 0 (min t 1))).subtype_mk
    have hm : Measurable fun ω => f ω (segmentPoint (z ω) t) :=
      hf.comp (measurable_id.prodMk harg)
    exact (hm.div (Complex.continuous_ofReal.measurable.comp hm.norm)).prodMk measurable_const
  have hr := Real.measurable_log.comp (hf.comp (measurable_id.prodMk hz)).norm
  exact (Complex.continuous_ofReal.measurable.comp hr).add
    ((Complex.continuous_ofReal.measurable.comp ((N21_3.measurable_liftInc 0 1).comp hP)).mul_const _)

theorem normalizedLogRead_eq {f L : ℂ → ℂ} {z : ℂ} (hz : z ∈ D)
    (hL : ContinuousOn L D) (h0 : L 0 = 0) (hexp : ∀ w ∈ D, Complex.exp (L w) = f w) :
    normalizedLogRead f z = L z := by
  have hc : Continuous (segmentPoint z) := ((continuous_const.max
    (continuous_id.min continuous_const)).smul continuous_const)
  have hD (t : ℝ) : segmentPoint z t ∈ D := segmentPoint_mem hz t
  let V := fun t => (L (segmentPoint z t)).im
  have hV : Continuous V := Complex.continuous_im.comp (hL.comp_continuous hc hD)
  have hphase : (fun t => f (segmentPoint z t) / (‖f (segmentPoint z t)‖ : ℂ)) = fun t => cis (V t) := by
    funext t
    let w := segmentPoint z t
    have he : Complex.exp (L w) = f w := hexp w (hD t)
    have hn : ‖f w‖ = Real.exp (L w).re := by rw [← he, Complex.norm_exp]
    have ha := N29_1.argOf_exp_im (L w)
    rw [he] at ha
    change f w / (‖f w‖ : ℂ) = cis (L w).im
    have H : (‖f w‖ : ℂ) ≠ 0 := by rw [hn]; exact_mod_cast (Real.exp_ne_zero _)
    calc
      f w / (‖f w‖ : ℂ) = ((‖f w‖ : ℂ) * cis (L w).im) / (‖f w‖ : ℂ) :=
        congrArg (fun a => a / (‖f w‖ : ℂ)) ha.2
      _ = cis (L w).im := by rw [mul_comm, mul_div_cancel_right₀ _ H]
  have h1 : V (0 + 1) = (L z).im := by norm_num [V, segmentPoint]
  have h2 : V 0 = 0 := by simp [V, segmentPoint, h0]
  have hre : Real.log ‖f z‖ = (L z).re := by rw [← hexp z hz, Complex.norm_exp, Real.log_exp]
  rw [normalizedLogRead, hphase, N21_3.liftInc_eq hV 0 (by norm_num : 0 ≤ (1 : ℝ)), h1, h2, sub_zero,
    hre, Complex.re_add_im]

end IGBlueprint.Lib.N29_2
