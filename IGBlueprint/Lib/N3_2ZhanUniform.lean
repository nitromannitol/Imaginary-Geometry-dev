import IGBlueprint.Lib.N3_2ZhanDrift

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory

namespace IGBlueprint.Lib.N3_2

/-- The logarithmic derivative is uniformly bounded all the way to the
right endpoint, by the beta dominator and strictly positive denominator. -/
theorem eulerLogDerivative_uniform {a q : ℝ} (ha : 0<a) (hq : 0<q) :
    ∃ C : ℝ,0≤C ∧ ∀ x∈Ico (0:ℝ) 1,|eulerLogDerivative a q x|≤C := by
  let B := ∫ t in Ioo (0:ℝ) 1,eulerWeight a (min q (2*q-1)) t
  let m := eulerIntegral a q 1
  have hB : 0≤B := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2]) _)
  have hm : 0<m := eulerIntegral_pos ha hq (by norm_num)
  refine ⟨q*B/m,div_nonneg (mul_nonneg hq.le hB) hm.le,?_⟩
  intro x hx
  have hxm : x∈Icc (0:ℝ) 1 := ⟨hx.1,hx.2.le⟩
  have hx' : x∈Ioo (-1:ℝ) 1 := ⟨by linarith [hx.1],hx.2⟩
  have hw : Measurable (eulerWeight a q) := by unfold eulerWeight; fun_prop
  have hi := integrable_eulerWeight ha (by linarith : -1<q)
  have hM1 : IntegrableOn (fun t=>eulerWeight a q t*t*(1-x*t)^(q-1)) (Ioo (0:ℝ) 1) :=
    integrable_power_moment (hw.mul measurable_id) (integrable_weight_mul_id hw hi) hx'
  have hM : eulerMoment (fun t=>eulerWeight a q t*t) (q-1) x≤B := by
    apply integral_mono_ae hM1 (integrable_eulerWeight ha (lt_min (by linarith) (by linarith)))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (eulerMoment_uniform_bound hq hxm ht).2
  have hMnonneg : 0≤eulerMoment (fun t=>eulerWeight a q t*t) (q-1) x := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (eulerMoment_uniform_bound hq hxm ht).1
  obtain ⟨-,hU⟩ := eulerHyp_bounds ha hq
  have h0 := eulerIntegral_pos ha hq (show (0:ℝ)∈Icc 0 1 by norm_num)
  have hden : m≤eulerIntegral a q x := (div_le_div_iff_of_pos_right h0).1 (hU x hxm).1
  have hneg := (eulerLogDerivative_bounds ha hq hx).2
  rw [abs_of_nonpos hneg,eulerLogDerivative_eq ha hq hx,←neg_div,neg_mul,neg_neg]
  calc
    q*eulerMoment (fun t=>eulerWeight a q t*t) (q-1) x/eulerIntegral a q x ≤ q*B/eulerIntegral a q x :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM hq.le) (hm.le.trans hden)
    _ ≤ q*B/m := div_le_div_of_nonneg_left (mul_nonneg hq.le hB) hm hden

/-- The positive-force intermediate drift coefficient is bounded, as
required for the log-gap lifetime argument of Theorem 3.1. -/
theorem intermediateG_uniform {k ρ : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) :
    ∃ C : ℝ,0≤C ∧ ∀ x∈Ico (0:ℝ) 1,|intermediateG k ρ x|≤C := by
  by_cases h : ρ=0
  · exact ⟨0,le_rfl,fun x hx=>by simp [intermediateG,h]⟩
  have ha : 0<2*ρ/k := div_pos (mul_pos (by norm_num) (lt_of_le_of_ne hρ (Ne.symm h))) hk
  have hq : 0<4/k-1 := sub_pos.mpr ((lt_div_iff₀ hk).2 (by linarith))
  obtain ⟨C,hC,hbound⟩ := eulerLogDerivative_uniform ha hq
  refine ⟨ρ+k*C,by positivity,fun x hx=>?_⟩
  rw [intermediateG,if_neg h]
  calc
    |ρ+k*x*eulerLogDerivative (2*ρ/k) (4/k-1) x| ≤ |ρ|+|k*x*eulerLogDerivative (2*ρ/k) (4/k-1) x| := abs_add_le _ _
    _ = ρ+k*x*|eulerLogDerivative (2*ρ/k) (4/k-1) x| := by rw [abs_of_nonneg hρ,abs_mul,abs_mul,abs_of_nonneg hk.le,abs_of_nonneg hx.1]
    _ ≤ ρ+k*C := by
      have hx' := mul_le_mul_of_nonneg_left hx.2.le hk.le
      simpa only [mul_one] using add_le_add_right (mul_le_mul hx' (hbound x hx) (abs_nonneg _) (by positivity)) ρ

end IGBlueprint.Lib.N3_2
