import QuantumZipper.Proofs.GFF.K3.BubbleHardy
import Mathlib.MeasureTheory.Integral.CircleAverage

/-! Angular Poincaré inequality for a circle meeting the zero set of
a smooth compact energy test. A constant larger than the optimal
angular constant suffices for the vanishing annulus variance. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Real Complex
open QuantumZipper.K3

namespace IGBlueprint.Lib.N30_2AnnulusCircle

/-- A continuously differentiable real function with one zero in a
fixed interval has squared values bounded by length times the total
squared derivative on that interval. -/
theorem sq_le_length_mul_deriv {u du : ℝ → ℝ} (hdu : Continuous du) (hd : ∀ t, HasDerivAt u (du t) t)
    {a b t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (h0 : u s = 0) :
    u t ^ 2 ≤ (b-a) * ∫ x in a..b, du x ^ 2 := by
  let c := min s t
  let d := max s t
  have hcd : c ≤ d := min_le_max
  have hac : a ≤ c := le_min hs.1 ht.1
  have hdb : d ≤ b := max_le hs.2 ht.2
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := c) (b := d) (fun x _ => hd x) (hdu.intervalIntegrable _ _)
  have he : u t ^ 2 = (∫ x in c..d, du x)^2 := by
    rw [hFTC]
    rcases le_total s t with h | h
    · rw [show c=s from min_eq_left h,show d=t from max_eq_right h,h0,sub_zero]
    · rw [show c=t from min_eq_right h,show d=s from max_eq_left h,h0,zero_sub,neg_sq]
  have hmono := intervalIntegral.integral_mono_interval (μ := volume) hac hcd hdb
    (ae_of_all _ fun x => sq_nonneg (du x)) ((hdu.pow 2).intervalIntegrable a b)
  have hnon : 0 ≤ ∫ x in c..d, du x ^2 := intervalIntegral.integral_nonneg hcd (fun _ _ => sq_nonneg _)
  rw [he]
  exact (interval_cauchy_schwarz_sq hdu hcd).trans
    (mul_le_mul (by linarith) hmono hnon (sub_nonneg.2 (ht.1.trans ht.2)))

/-- Every circle of positive radius is swept by the fixed interval
`[-π,π]`, with a strict left endpoint sufficient. -/
theorem exists_circle_angle {z w : ℂ} {r : ℝ} (hr : 0 < r) (hw : w ∈ sphere z r) :
    ∃ θ ∈ Icc (-Real.pi) Real.pi, circleMap z r θ = w := by
  have he : circleMap z r '' Ioc (-Real.pi) Real.pi = sphere z |r| := by
    rw [← range_circleMap,← (periodic_circleMap z r).image_Ioc Real.two_pi_pos (-Real.pi)]
    congr 2
    ring
  rw [abs_of_pos hr] at he
  obtain ⟨θ,hθ,heθ⟩ := he.symm ▸ hw
  exact ⟨θ,Ioc_subset_Icc_self hθ,heθ⟩

/-- A zero at one point of a circle bounds every angular reading by
its normalized gradient energy on the entire circle. -/
theorem circle_sq_le_energy {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hzero : ∃ w ∈ sphere z r, f w = 0) {θ : ℝ} (hθ : θ ∈ Icc (-Real.pi) Real.pi) :
    f (circleMap z r θ)^2 ≤ (2*Real.pi)*r^2 * ∫ α in -Real.pi..Real.pi, ‖fderiv ℝ f (circleMap z r α)‖^2 := by
  let u (t : ℝ) := f (circleMap z r t)
  let du (t : ℝ) := fderiv ℝ f (circleMap z r t) (circleMap 0 r t * Complex.I)
  have hdu : Continuous du := ((hf.continuous_fderiv one_ne_zero).comp (continuous_circleMap z r)).clm_apply
    ((continuous_circleMap 0 r).mul continuous_const)
  have hd (t : ℝ) : HasDerivAt u (du t) t :=
    ((hf.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t (hasDerivAt_circleMap z r t)
  obtain ⟨w,hw,hw0⟩ := hzero
  obtain ⟨s,hs,he⟩ := exists_circle_angle hr hw
  have hs0 : u s = 0 := by change f (circleMap z r s) = 0; rw [he,hw0]
  have hu := sq_le_length_mul_deriv hdu hd hθ hs hs0
  have hD : Continuous (fun α => ‖fderiv ℝ f (circleMap z r α)‖^2) :=
    ((hf.continuous_fderiv one_ne_zero).comp (continuous_circleMap z r)).norm.pow 2
  have hbound : ∀ α ∈ Icc (-Real.pi) Real.pi, du α ^2 ≤ r^2 * ‖fderiv ℝ f (circleMap z r α)‖^2 := by
    intro α _
    have hi := (fderiv ℝ f (circleMap z r α)).le_opNorm (circleMap 0 r α * Complex.I)
    rw [norm_mul,norm_I,mul_one,norm_circleMap_zero,abs_of_pos hr,Real.norm_eq_abs] at hi
    change |du α| ≤ _ at hi
    nlinarith [sq_abs (du α),abs_nonneg (du α),mul_nonneg (norm_nonneg (fderiv ℝ f (circleMap z r α))) hr.le,
      sq_nonneg (‖fderiv ℝ f (circleMap z r α)‖*r - |du α|)]
  have hb := intervalIntegral.integral_mono_on (μ := volume) (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos])
    ((hdu.pow 2).intervalIntegrable _ _) ((hD.const_mul (r^2)).intervalIntegrable _ _) hbound
  rw [intervalIntegral.integral_const_mul] at hb
  calc
    f (circleMap z r θ)^2 ≤ (Real.pi-(-Real.pi)) * ∫ α in -Real.pi..Real.pi, du α^2 := hu
    _ ≤ (Real.pi-(-Real.pi)) * (r^2 * ∫ α in -Real.pi..Real.pi, ‖fderiv ℝ f (circleMap z r α)‖^2) :=
      mul_le_mul_of_nonneg_left hb (by linarith [Real.pi_pos])
    _ = _ := by ring

end IGBlueprint.Lib.N30_2AnnulusCircle
