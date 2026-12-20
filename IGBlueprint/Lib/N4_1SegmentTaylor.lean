import IGBlueprint.Lib.N4_1
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Divided differences of a chart along a complex segment. The second
formula keeps the cancellation when a shared force hits the driver. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
namespace IGBlueprint.Lib.N4_1

def along (w v : ℂ) (r : ℝ) := w + (r : ℂ) * (v-w)

theorem along_mem {O : Set ℂ} (hO : Convex ℝ O) {w v : ℂ} (hw : w ∈ O) (hv : v ∈ O)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : along w v r ∈ O := by
  have h := hO hw hv (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel 1 r)
  rw [show along w v r = (1-r) • w + r • v by
    simp only [along,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]
    ring]
  exact h

theorem along_deriv {f : ℂ → ℂ} {w v : ℂ} {r : ℝ}
    (hf : DifferentiableAt ℂ f (along w v r)) :
    HasDerivAt (fun s => f (along w v s)) (deriv f (along w v r) * (v-w)) r := by
  have hh : HasDerivAt (fun z : ℂ => w + z * (v-w)) (v-w) (r : ℂ) := by
    simpa using (((hasDerivAt_id' (r : ℂ)).mul_const (v-w)).const_add w)
  exact (hf.hasDerivAt.comp (r : ℂ) hh).comp_ofReal

variable {f : ℂ → ℂ} {w v : ℂ} {O : Set ℂ} (ho : IsOpen O) (hc : Convex ℝ O)
    (hf : DifferentiableOn ℂ f O) (hw : w ∈ O) (hv : v ∈ O)
include ho hc hf hw hv

theorem segment_slope :
    dslope f w v = ∫ r : ℝ in 0..1, deriv f (along w v r) := by
  by_cases h : v = w
  · subst v
    simp [along,intervalIntegral.integral_const]
  have hd (r) (hr : r ∈ uIcc (0 : ℝ) 1) :=
    along_deriv (v := v) (w := w) (r := r) (hf.differentiableAt
      (ho.mem_nhds (along_mem hc hw hv (by rwa [uIcc_of_le zero_le_one] at hr))))
  have hi : ContinuousOn (fun r => deriv f (along w v r)) (uIcc (0 : ℝ) 1) :=
    (hf.deriv ho).continuousOn.comp (by unfold along; fun_prop)
      (fun _ hr => along_mem hc hw hv (by rwa [uIcc_of_le zero_le_one] at hr))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.mul continuousOn_const).intervalIntegrable
  rw [intervalIntegral.integral_mul_const] at he
  have h1 : along w v 1 = v := by simp only [along,Complex.ofReal_one]; ring
  have h0 : along w v 0 = w := by simp [along]
  rw [h1,h0] at he
  rw [dslope_of_ne f h,slope_def_field,div_eq_iff (sub_ne_zero.2 h)]
  exact he.symm

theorem segment_second :
    dslope (dslope f w) w v =
      ∫ r : ℝ in 0..1, (1 - (r : ℂ)) * deriv (deriv f) (along w v r) := by
  by_cases h : v = w
  · subst v
    obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.1 ho w hw
    have hd := deriv_deriv_eq (hf.mono hsub) hδ
    have hi (r : ℝ) (_ : r ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun s : ℝ => (s : ℂ) - (s : ℂ)^2 / 2) (1-(r : ℂ)) r := by
      have h1 := hasDerivAt_id' (r : ℂ)
      convert (h1.sub ((h1.pow 2).div_const 2)).comp_ofReal using 1
      · funext s
        rfl
      · norm_num
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hi
      ((show Continuous (fun r : ℝ => (1 : ℂ) - (r : ℂ)) by fun_prop).intervalIntegrable _ _)
    simp only [along,sub_self,mul_zero,add_zero,dslope_same,intervalIntegral.integral_mul_const,
      he,hd,Complex.ofReal_one,Complex.ofReal_zero]
    ring
  let g (r : ℝ) := f (along w v r) + (1 - (r : ℂ)) * deriv f (along w v r) * (v-w)
  have hd (r) (hr : r ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt g ((1-(r : ℂ)) * deriv (deriv f) (along w v r) * (v-w)^2) r := by
    have hx := ho.mem_nhds (along_mem hc hw hv (r := r) (by rwa [uIcc_of_le zero_le_one] at hr))
    have ha := along_deriv (w := w) (v := v) (r := r) (hf.differentiableAt hx)
    have hb := along_deriv (w := w) (v := v) (r := r) ((hf.deriv ho).differentiableAt hx)
    have ht := ((hasDerivAt_id' r).ofReal_comp.const_sub (1 : ℂ))
    convert ha.add ((ht.mul hb).mul_const (v-w)) using 1
    all_goals first | rfl | (simp; ring)
  have hi : ContinuousOn (fun r => deriv (deriv f) (along w v r)) (uIcc (0 : ℝ) 1) :=
    ((hf.deriv ho).deriv ho).continuousOn.comp (by unfold along; fun_prop)
      (fun _ hr => along_mem hc hw hv (by rwa [uIcc_of_le zero_le_one] at hr))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuousOn_const.sub Complex.continuous_ofReal.continuousOn).mul hi).mul
      continuousOn_const).intervalIntegrable
  rw [intervalIntegral.integral_mul_const] at he
  have h1 : along w v 1 = v := by simp only [along,Complex.ofReal_one]; ring
  have h0 : along w v 0 = w := by simp [along]
  simp only [g,h1,h0,Complex.ofReal_one,Complex.ofReal_zero,sub_self,zero_mul,add_zero,
    sub_zero,one_mul] at he
  rw [dslope_of_ne _ h,slope_def_field,dslope_same,dslope_of_ne _ h,slope_def_field]
  apply mul_right_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr h))
  rw [he]
  field_simp
  ring

end IGBlueprint.Lib.N4_1
