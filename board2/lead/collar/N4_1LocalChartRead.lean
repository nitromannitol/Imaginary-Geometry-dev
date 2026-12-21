import IGBlueprint.Lib.N4_1ChartDrift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Regularized drift and image innovation are determined by the
current protected chart observations. No random integral over a
singular force drift is needed for their measurable readings. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Metric
namespace IGBlueprint.Lib.N4_1

theorem local_contact_read {f : ℂ → ℂ} {w v W V a : ℝ}
    (ha : deriv f w=a) (hW : f w=W) (hV : f v=V)
    (hn : w≠v → f w≠f v)
    (hh : ∃ r>0, DifferentiableOn ℂ f (ball (w:ℂ) r)) :
    driverCorrection f w v =
      if w=v then deriv (deriv f) w/(2*(a:ℂ))
      else (a:ℂ)/((W:ℂ)-V)-1/((w:ℂ)-v) := by
  split
  · rename_i h
    obtain ⟨r,hr,hf⟩ := hh
    rw [← h,correction_diag hf hr,ha]
  · rename_i h
    rw [correction_off (Complex.ofReal_injective.ne h) (hn h),ha,hW,hV]

theorem measurable_local_chart_drift {Ω : Type*} {ι : Type} [MeasurableSpace Ω] [Fintype ι]
    (q : ℝ) (b : ι → ℝ) {f : Ω → ℂ → ℂ} {w a W R : Ω → ℝ} {v V : ι → Ω → ℝ}
    (hw : Measurable w) (hv : ∀ i, Measurable (v i)) (hW : Measurable W)
    (hV : ∀ i, Measurable (V i)) (ha : Measurable a) (hR : Measurable R)
    (hsec : Measurable (fun ω => deriv (deriv (f ω)) (w ω)))
    (ha' : ∀ ω, deriv (f ω) (w ω)=a ω)
    (hW' : ∀ ω, f ω (w ω)=W ω) (hV' : ∀ ω i, f ω (v i ω)=V i ω)
    (hn : ∀ ω i, w ω≠v i ω → f ω (w ω)≠f ω (v i ω))
    (hh : ∀ ω, ∃ r>0, DifferentiableOn ℂ (f ω) (ball (w ω:ℂ) r)) :
    Measurable (fun ω : Ω => chartDrift (ι := ι) q b (f ω) (w ω) (fun i : ι => (v i ω:ℂ)) (R ω)) := by
  have hc := Complex.continuous_ofReal.measurable
  have hi (i : ι) : Measurable (fun ω => driverCorrection (f ω) (w ω) (v i ω)) := by
    simp_rw [fun ω => local_contact_read (ha' ω) (hW' ω) (hV' ω i) (hn ω i) (hh ω)]
    refine Measurable.ite (measurableSet_eq_fun hw (hv i)) (hsec.div (measurable_const.mul (hc.comp ha))) ?_
    exact ((hc.comp ha).div ((hc.comp hW).sub (hc.comp (hV i)))).sub
      (measurable_const.div ((hc.comp hw).sub (hc.comp (hv i))))
  unfold chartDrift
  simp_rw [ha']
  exact (Complex.continuous_re.measurable.comp
    ((((measurable_const.mul hsec).div (hc.comp ha)).sub
      (Finset.measurable_sum _ fun i _ => measurable_const.mul (hi i))).add (hc.comp hR))).div_const _

theorem local_compensator_read {ι : Type*} [Fintype ι] {W : ℝ → ℝ} {V : ℝ → ι → ℝ}
    (q : ℝ) (b : ι → ℝ) {S : ℝ} (hS : 0≤S)
    (hi : ∀ i, IntervalIntegrable (fun u => 2/(V u i-W u)) volume 0 S)
    (he : ∀ i, V S i=V 0 i+∫ u in (0:ℝ)..S, 2/(V u i-W u)) :
    (∫ u in (0:ℝ)..S, (∑ i, b i/(W u-V u i))/Real.sqrt q)=
      (∑ i, (-b i/2)*(V S i-V 0 i))/Real.sqrt q := by
  have h : (fun u => ∑ i, b i/(W u-V u i)) =
      fun u => ∑ i, (-b i/2)*(2/(V u i-W u)) := by
    funext u
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← neg_sub (W u) (V u i),div_neg]
    ring
  rw [intervalIntegral.integral_div,h,intervalIntegral.integral_finsetSum fun i _ => (hi i).const_mul _]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul,he i,add_sub_cancel_left]

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.measurable_local_chart_drift
#print axioms IGBlueprint.Lib.N4_1.local_compensator_read
