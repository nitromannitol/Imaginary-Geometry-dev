import IGBlueprint.Fields
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import IGBlueprint.Lib.N29_2TestEvaluation
import QuantumZipper.Proofs.GFF.K3.GreenLower1
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.CircleAverage
import IGBlueprint.Laws
import QuantumZipper.Proofs.LQG.GoodSample


/-! Deterministic inputs for the approved local quantum measure encoding.
The guarded scalar limit is Borel, and the exact radial mollifier has
positive finite normalization and smooth compact support. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N76_1ReadBasics

/-- The explicit real-sequence limit with zero default is measurable
for every measurable family of real pairings. -/
theorem measurable_scalarChoice {A : Type*} [MeasurableSpace A] {a : ℕ → A → ℝ}
    (ha : ∀ n, Measurable (a n)) :
    Measurable fun x => if h : ∃ v, Tendsto (fun n => a n x) atTop (𝓝 v) then h.choose else 0 := by
  have hlim : Measurable fun x => limUnder atTop (fun n => a n x) :=
    (StronglyMeasurable.limUnder fun n => (ha n).stronglyMeasurable).measurable
  have hset := measurableSet_exists_tendsto (l:=atTop) ha
  have he : (fun x => if h : ∃ v, Tendsto (fun n => a n x) atTop (𝓝 v) then h.choose else 0) =
      fun x => if ∃ v, Tendsto (fun n => a n x) atTop (𝓝 v) then limUnder atTop (fun n => a n x) else 0 := by
    funext x
    by_cases hx : ∃ v, Tendsto (fun n => a n x) atTop (𝓝 v)
    · rw [dif_pos hx,if_pos hx,hx.choose_spec.limUnder_eq]
    · rw [dif_neg hx,if_neg hx]
  rw [he]
  exact Measurable.ite hset hlim measurable_const

/-- The actual closed-ball containment predicate is Borel, including
at the available radius and for an empty complement. -/
theorem measurableSet_ball_inside {E : Type*} [MetricSpace E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] {O : Set E} (hO : IsOpen O) :
    MeasurableSet {p : E × ℝ | closedBall p.1 p.2 ⊆ O} := by
  by_cases hne : Oᶜ.Nonempty
  · have he : {p : E × ℝ | closedBall p.1 p.2 ⊆ O} =
        {p : E × ℝ | p.2 < infDist p.1 Oᶜ} := by
      ext p
      constructor
      · intro hp
        by_contra h
        obtain ⟨y,hy,hd⟩ := hO.isClosed_compl.exists_infDist_eq_dist hne p.1
        have hball : y∈closedBall p.1 p.2 := by
          rw [mem_closedBall,dist_comm,←hd]
          exact le_of_not_gt h
        exact hy (hp hball)
      · intro hp y hy
        by_contra h
        have hdist := infDist_le_dist_of_mem (show y∈Oᶜ from h) (x:=p.1)
        exact (not_le_of_gt hp) (hdist.trans (by simpa [dist_comm] using hy))
    rw [he]
    exact measurableSet_lt measurable_snd ((continuous_infDist_pt Oᶜ).measurable.comp measurable_fst)
  · have he : O = univ := by
      apply Set.eq_univ_of_forall
      intro x
      by_contra hx
      exact hne ⟨x,hx⟩
    rw [he]
    simp

/-- The exact frozen mollifier is the standard smooth exponential glue
evaluated at one minus the squared Euclidean norm. -/
theorem radial_mollifier_eq :
    (fun z : ℂ => if ‖z‖<1 then Real.exp (-(1-‖z‖^2)⁻¹) else 0) =
      expNegInvGlue ∘ fun z : ℂ => 1-‖z‖^2 := by
  funext z
  by_cases h : ‖z‖<1
  · have hp : 0<1-‖z‖^2 := by nlinarith [norm_nonneg z]
    simp [Function.comp_apply,expNegInvGlue,h,not_le_of_gt hp]
  · have hp : 1-‖z‖^2≤0 := by nlinarith [le_of_not_gt h,norm_nonneg z]
    simp [Function.comp_apply,expNegInvGlue,h,hp]

theorem radial_mollifier_smooth :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℂ => if ‖z‖<1 then Real.exp (-(1-‖z‖^2)⁻¹) else 0) := by
  rw [radial_mollifier_eq]
  exact expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem radial_mollifier_support :
    HasCompactSupport (fun z : ℂ => if ‖z‖<1 then Real.exp (-(1-‖z‖^2)⁻¹) else 0) := by
  apply (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  by_contra hn
  exact hz (if_neg (not_lt_of_ge (le_of_not_ge hn)))

theorem radial_mollifier_normalizer :
    0<∫ z : ℂ, if ‖z‖<1 then Real.exp (-(1-‖z‖^2)⁻¹) else 0 := by
  apply radial_mollifier_smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    radial_mollifier_support
  · intro z
    change 0 ≤ (if ‖z‖ < 1 then Real.exp (-(1-‖z‖^2)⁻¹) else 0)
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  · exact (show (if ‖(0:ℂ)‖<1 then Real.exp (-(1-‖(0:ℂ)‖^2)⁻¹) else 0)≠0 from by
      simp [Real.exp_ne_zero])

end IGBlueprint.Lib.N76_1ReadBasics

#print axioms IGBlueprint.Lib.N76_1ReadBasics.measurable_scalarChoice
#print axioms IGBlueprint.Lib.N76_1ReadBasics.measurableSet_ball_inside
#print axioms IGBlueprint.Lib.N76_1ReadBasics.radial_mollifier_smooth
#print axioms IGBlueprint.Lib.N76_1ReadBasics.radial_mollifier_normalizer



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
  letI : IsFiniteMeasure μ := ⟨by simp [μ,Real.volume_Ioc]⟩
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
theorem measurable_guarded_pairing {U : Window} {A : Type*} [MeasurableSpace A]
    {E : Set A} (hE : MeasurableSet E) {f : A → ℂ → ℝ}
    (hf : ∀ z, Measurable fun a => f a z)
    (hgood : ∀ a∈E, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f a) ∧ HasCompactSupport (f a) ∧ tsupport (f a) ⊆ points U) :
    Measurable fun p : Fld U × A => if p.2∈E then p.1 (asTest U (f p.2)) else 0 := by
  let φ (a : A) : Test U := if ha : a∈E then
    ⟨f a,(hgood a ha).1,(hgood a ha).2.1,(hgood a ha).2.2⟩ else 0
  have hφ (z : ℂ) : Measurable fun a => φ a z := by
    have he : (fun a => φ a z) = fun a => if a∈E then f a z else 0 := by
      funext a
      by_cases ha : a∈E <;> simp [φ,ha]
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
      rw [show φ p.2 z=f p.2 z by simp [φ,hp]]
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

variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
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
