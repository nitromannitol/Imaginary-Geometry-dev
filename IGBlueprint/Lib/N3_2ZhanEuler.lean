import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory

namespace IGBlueprint.Lib.N3_2

/-- Real beta-integral weight on the open unit interval. -/
def eulerWeight (a q : ℝ) (t : ℝ) : ℝ := t^(a-1)*(1-t)^q

/-- The Euler integral of the intermediate-SLE hypergeometric equation,
for a positive force: a = 2ρ/κ and q = 4/κ-1. -/
def eulerIntegral (a q x : ℝ) : ℝ :=
  ∫ t in Ioo (0:ℝ) 1,eulerWeight a q t*(1-x*t)^q

def eulerHyp (a q x : ℝ) : ℝ := eulerIntegral a q x / eulerIntegral a q 0

theorem integrable_eulerWeight {a q : ℝ} (ha : 0<a) (hq : -1<q) :
    IntegrableOn (eulerWeight a q) (Ioo (0:ℝ) 1) := by
  have h := Complex.betaIntegral_convergent (u:=(a:ℂ)) (v:=((q+1:ℝ):ℂ))
    (by simpa using ha) (by simp; linarith)
  have h' := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0:ℝ)≤1)).1 h
  apply h'.norm.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht0 : 0≤t := ht.1.le
  have ht1 : 0≤1-t := by linarith [ht.2]
  have e1 : (t:ℂ)-(0:ℂ)=t := by simp
  have eq1 : (t:ℂ)^((a:ℂ)-1)=((t^(a-1):ℝ):ℂ) := by
    rw [Complex.ofReal_cpow ht0]
    push_cast
    rfl
  have eq2 : (1-(t:ℂ))^(((q+1:ℝ):ℂ)-1)=(((1-t)^q:ℝ):ℂ) := by
    rw [Complex.ofReal_cpow ht1]
    push_cast
    congr 1 <;> ring
  rw [eq1,eq2]
  simp [eulerWeight,Complex.norm_real,abs_of_nonneg (Real.rpow_nonneg ht0 _),abs_of_nonneg (Real.rpow_nonneg ht1 _)]

theorem integrable_eulerIntegrand {a q x : ℝ} (ha : 0<a) (hq : 0<q)
    (hx : x∈Icc (0:ℝ) 1) :
    IntegrableOn (fun t=>eulerWeight a q t*(1-x*t)^q) (Ioo (0:ℝ) 1) := by
  apply (integrable_eulerWeight ha (by linarith : -1<q)).mono'
  · exact (by unfold eulerWeight; fun_prop : Measurable (fun t=>eulerWeight a q t*(1-x*t)^q)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hxt : 0≤x*t := mul_nonneg hx.1 ht.1.le
    have hxt' : x*t≤1 := (mul_le_mul_of_nonneg_right hx.2 ht.1.le).trans (by linarith [ht.2])
    have hw : 0≤eulerWeight a q t := mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2]) _)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hw (Real.rpow_nonneg (by linarith) _))]
    exact mul_le_of_le_one_right hw (Real.rpow_le_one (by linarith) (by linarith) hq.le)

theorem eulerIntegral_pos {a q x : ℝ} (ha : 0<a) (hq : 0<q) (hx : x∈Icc (0:ℝ) 1) :
    0<eulerIntegral a q x := by
  have hi := integrable_eulerIntegrand ha hq hx
  have hp (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : 0<eulerWeight a q t*(1-x*t)^q := by
    have hxt := mul_le_mul_of_nonneg_right hx.2 ht.1.le
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos ht.1 _) (Real.rpow_pos_of_pos (by linarith [ht.2]) _))
      (Real.rpow_pos_of_pos (by linarith [ht.2]) _)
  apply (setIntegral_pos_iff_support_of_nonneg_ae (f:=fun t=>eulerWeight a q t*(1-x*t)^q) ?_ hi).2
  · have he : Function.support (fun t=>eulerWeight a q t*(1-x*t)^q) ∩ Ioo (0:ℝ) 1 = Ioo 0 1 :=
      Subset.antisymm inter_subset_right fun t ht=>⟨(hp t ht).ne',ht⟩
    rw [he,Real.volume_Ioo]
    norm_num
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hp t ht).le

/-- Monotonicity of the normalized positive Euler solution on the full
closed unit interval. In particular it is bounded away from zero. -/
theorem eulerHyp_bounds {a q : ℝ} (ha : 0<a) (hq : 0<q) :
    0<eulerHyp a q 1 ∧ ∀ x∈Icc (0:ℝ) 1,eulerHyp a q 1≤eulerHyp a q x ∧ eulerHyp a q x≤1 := by
  have h0 : (0:ℝ)∈Icc 0 1 := by norm_num
  have h1 : (1:ℝ)∈Icc 0 1 := by norm_num
  have hpos := eulerIntegral_pos ha hq h0
  have hanti {x y : ℝ} (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hxy : x≤y) :
      eulerIntegral a q y≤eulerIntegral a q x := by
    apply integral_mono_ae (integrable_eulerIntegrand ha hq hy) (integrable_eulerIntegrand ha hq hx)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 := ht.1.le
    have hw : 0≤eulerWeight a q t := mul_nonneg (Real.rpow_nonneg ht0 _) (Real.rpow_nonneg (by linarith [ht.2]) _)
    have hyt := mul_le_mul_of_nonneg_right hy.2 ht0
    have hxt := mul_le_mul_of_nonneg_right hxy ht0
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [ht.2]) (by linarith) hq.le) hw
  refine ⟨div_pos (eulerIntegral_pos ha hq h1) hpos,fun x hx=>⟨?_,?_⟩⟩
  · exact div_le_div_of_nonneg_right (hanti hx h1 hx.2) hpos.le
  · exact (div_le_one hpos).2 (hanti h0 hx hx.1)

end IGBlueprint.Lib.N3_2
