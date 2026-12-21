import IGBlueprint.Lib.N29_2TestEvaluation
import QuantumZipper.Proofs.GFF.K3.GreenLower1
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.CircleAverage
import IGBlueprint.Laws
import QuantumZipper.Proofs.LQG.GoodSample


/-! Smoothness, support, and parameter measurability for the actual
circle convolution appearing in the local quantum measure readings. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Complex
open scoped Classical ContDiff

namespace IGBlueprint.Lib.N76_1CircleKernel

/-- Integrating a smooth compactly supported translated bump around a
circle gives an actual smooth function of the test variable. -/
theorem smooth_circle_convolution {f : ℂ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hc : HasCompactSupport f) (z : ℂ) (r : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => Real.circleAverage (fun v => f (w-v)) z r) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2*Real.pi))
  let ν : Measure ℂ := μ.map (circleMap z r)
  letI : IsFiniteMeasure μ := ⟨by
    rw [show μ=volume.restrict (Ioc 0 (2*Real.pi)) from rfl,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact (measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top⟩
  letI : IsFiniteMeasure ν := μ.isFiniteMeasure_map _
  have he : (fun w => Real.circleAverage (fun v => f (w-v)) z r) =
      fun w => (2*Real.pi)⁻¹ * ∫ v,f (w-v) ∂ν := by
    funext w
    rw [Real.circleAverage_def,intervalIntegral.integral_of_le (by positivity),smul_eq_mul]
    congr 1
    rw [integral_map (continuous_circleMap z r).aemeasurable]
    exact (hf.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  rw [he,contDiff_infty]
  intro n
  exact contDiff_const.mul (QuantumZipper.K3.contDiff_integral_comp_sub ν continuous_id n hf hc)

/-- Exact support bound from the radius of the circle and the support
radius of the translating bump. -/
theorem support_circle_convolution {f : ℂ → ℝ} {ε r : ℝ} {z : ℂ}
    (hr : 0≤r) (hf : ∀ w, ε<‖w‖ → f w=0) :
    tsupport (fun w => Real.circleAverage (fun v => f (w-v)) z r) ⊆ closedBall z (r+ε) := by
  apply closure_minimal _ isClosed_closedBall
  intro w hw
  by_contra hn
  have hdist : r+ε < dist w z := lt_of_not_ge (fun h => hn (mem_closedBall.2 h))
  apply hw
  apply Real.circleAverage_const_on_circle
  intro v hv
  have hzv : dist v z=r := by simpa [abs_of_nonneg hr] using mem_sphere.1 hv
  apply hf
  rw [← dist_eq_norm]
  linarith [dist_triangle w v z]

/-- The same family is measurable in the center and radius, pointwise
in the test variable. No regularity of a distribution is needed here. -/
theorem measurable_circle_convolution {f : ℂ → ℝ} (hf : Continuous f) (w : ℂ) :
    Measurable fun p : ℂ × ℝ => Real.circleAverage (fun v => f (w-v)) p.1 p.2 := by
  let g (p : (ℂ × ℝ) × ℝ) := f (w-circleMap p.1.1 p.1.2 p.2)
  have hg : Continuous g := by
    unfold g circleMap
    exact hf.comp (by fun_prop)
  have hI := hg.measurable.stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict (Ioc 0 (2*Real.pi)))
  simpa only [g,Real.circleAverage_def,intervalIntegral.integral_of_le (by positivity : 0≤2*Real.pi),smul_eq_mul]
    using hI.measurable.const_mul (2*Real.pi)⁻¹

/-- A guarded test-choice reader is Borel, even where the unguarded
choice of a test would have no specified values. -/
theorem measurable_guarded_pairing {U : Window} {A : Type} [MeasurableSpace A]
    {E : Set A} (hE : MeasurableSet E) {f : A → ℂ → ℝ}
    (hf : ∀ z, Measurable fun a => f a z)
    (hgood : ∀ a∈E, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f a) ∧ HasCompactSupport (f a) ∧ tsupport (f a) ⊆ points U) :
    Measurable fun p : Fld U × A => if p.2∈E then p.1 (asTest U (f p.2)) else 0 := by
  let φ (a : A) : Test U := if ha : a∈E then
    ⟨f a,(hgood a ha).1,(hgood a ha).2.1,(hgood a ha).2.2⟩ else 0
  have hφ (z : ℂ) : Measurable fun a => φ a z := by
    have he : (fun a => φ a z) = fun a => if a∈E then f a z else 0 := by
      funext a
      by_cases ha : a∈E
      · rw [if_pos ha]
        change (if h : a∈E then (⟨f a,(hgood a h).1,(hgood a h).2.1,(hgood a h).2.2⟩ : Test U) else 0) z = f a z
        rw [dif_pos ha]
        rfl
      · simp [φ,ha]
    rw [he]
    exact Measurable.ite hE (hf z) measurable_const
  have hm := N29_2.measurable_pairing_of_testEval φ hφ
  have he : (fun p : Fld U × A => p.1 (φ p.2)) =
      fun p => if p.2∈E then p.1 (asTest U (f p.2)) else 0 := by
    funext p
    by_cases hp : p.2∈E
    · rw [if_pos hp]
      congr 1
      ext z
      rw [show φ p.2 z=f p.2 z by
        change (if h : p.2∈E then (⟨f p.2,(hgood p.2 h).1,(hgood p.2 h).2.1,(hgood p.2 h).2.2⟩ : Test U) else 0) z = _
        rw [dif_pos hp]
        rfl]
      exact (Classical.epsilon_spec (show ∃ t : Test U,∀ z,t z=f p.2 z from
        ⟨⟨f p.2,(hgood p.2 hp).1,(hgood p.2 hp).2.1,(hgood p.2 hp).2.2⟩,fun _ => rfl⟩) z).symm
    · simp [φ,hp]
  rwa [he] at hm

end IGBlueprint.Lib.N76_1CircleKernel

#print axioms IGBlueprint.Lib.N76_1CircleKernel.smooth_circle_convolution
#print axioms IGBlueprint.Lib.N76_1CircleKernel.support_circle_convolution
#print axioms IGBlueprint.Lib.N76_1CircleKernel.measurable_circle_convolution
#print axioms IGBlueprint.Lib.N76_1CircleKernel.measurable_guarded_pairing



/-! Measurability of the actual weighted measure and of any continuous
compactly supported test integral under its nonnegative density. This
applies to the area, boundary, and strip approximations with their
fixed dyadic radii. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Topology
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N76_1WeightedReader

variable {A X : Type} [MeasurableSpace A] [MeasurableSpace X]
    {P : Measure X} [SFinite P] {w : A × X → ℝ}

/-- The genuine nonnegative weight defines a Borel measure-valued map. -/
theorem measurable_weight (hw : Measurable w) :
    Measurable fun a=>weight P (fun x=>w (a,x)) := by
  unfold weight
  exact measurable_withDensity (μ:=P) (ENNReal.measurable_ofReal.comp hw)

/-- The test integral of the weighted measure is a Borel function of the
parameter, even where the integral takes its default value. -/
theorem measurable_weight_integral [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [BorelSpace X] (hw : Measurable w) (h0 : ∀ p,0≤w p)
    {f : X → ℝ} (hf : Measurable f) :
    Measurable fun a=>∫ x,f x∂weight P (fun x=>w (a,x)) := by
  have he : (fun a=>∫ x,f x∂weight P (fun x=>w (a,x))) =
      fun a=>∫ x,w (a,x)*f x∂P := by
    funext a
    exact QuantumZipper.GoodSample.integral_withDensity_ofReal
      (hw.comp measurable_prodMk_left) (fun x=>h0 (a,x)) f
  rw [he]
  exact ((hw.mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right' (ν:=P)).measurable

end IGBlueprint.Lib.N76_1WeightedReader

#print axioms IGBlueprint.Lib.N76_1WeightedReader.measurable_weight
#print axioms IGBlueprint.Lib.N76_1WeightedReader.measurable_weight_integral
