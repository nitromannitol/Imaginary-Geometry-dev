import IGBlueprint.Fields
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import IGBlueprint.Lib.N29_2TestEvaluation
import QuantumZipper.Proofs.GFF.K3.GreenLower1
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import IGBlueprint.S76Quantum
import Mathlib.Topology.MetricSpace.Thickening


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



/-! Exact guarded readings of mollified circle averages. The test family
uses the frozen normalization and only reads genuine tests on its
specified closed-ball margin. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Metric Complex
open scoped Classical

namespace IGBlueprint.Lib.N76_1CircleRead

open N76_1ReadBasics N76_1CircleKernel

/-- The frozen mollifier formula, scaled before circle convolution. The
normalizing constant is its actual integral. -/
def scaledBump (ε : ℝ) (u : ℂ) :=
  (if ‖u/(ε:ℂ)‖<1 then Real.exp (-(1-‖u/(ε:ℂ)‖^2)⁻¹) else 0) /
    ((∫ z : ℂ, if ‖z‖<1 then Real.exp (-(1-‖z‖^2)⁻¹) else 0) * ε^2)

theorem scaledBump_smooth (ε : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (scaledBump ε) := by
  exact (radial_mollifier_smooth.comp (contDiff_id.div_const (ε:ℂ))).div_const _

theorem scaledBump_zero {ε : ℝ} (hε : 0<ε) {z : ℂ} (hz : ε<‖z‖) : scaledBump ε z=0 := by
  unfold scaledBump
  have he : ¬ ‖z/(ε:ℂ)‖<1 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hε,div_lt_iff₀ hε,one_mul]
    exact hz.not_gt
  rw [if_neg he,zero_div]

theorem scaledBump_compact {ε : ℝ} (hε : 0<ε) : HasCompactSupport (scaledBump ε) := by
  apply HasCompactSupport.intro (K:=closedBall (0:ℂ) ε) (isCompact_closedBall _ _)
  intro z hz
  exact scaledBump_zero hε (lt_of_not_ge (fun h=>hz (by simpa using h)))

/-- The actual circle convolution at mollifier radius `ε`. -/
def circleKernel (ε : ℝ) (p : ℂ × ℝ) (w : ℂ) :=
  Real.circleAverage (fun v => scaledBump ε (w-v)) p.1 p.2

theorem circleKernel_smooth {ε : ℝ} (hε : 0<ε) (p : ℂ × ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (circleKernel ε p) := smooth_circle_convolution (scaledBump_smooth ε) (scaledBump_compact hε) _ _

theorem circleKernel_support {ε : ℝ} (hε : 0<ε) (p : ℂ × ℝ) :
    tsupport (circleKernel ε p)⊆closedBall p.1 (|p.2|+ε) := by
  have he : circleKernel ε p = circleKernel ε (p.1,|p.2|) := by
    funext w
    exact (Real.circleAverage_abs_radius (f:=fun v=>scaledBump ε (w-v)) (c:=p.1) (R:=p.2)).symm
  rw [he]
  exact support_circle_convolution (abs_nonneg _) (fun _ h=>scaledBump_zero hε h)

theorem circleKernel_compact {ε : ℝ} (hε : 0<ε) (p : ℂ × ℝ) : HasCompactSupport (circleKernel ε p) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (circleKernel_support hε p)

theorem measurable_circleKernel (ε : ℝ) (w : ℂ) : Measurable fun p => circleKernel ε p w :=
  measurable_circle_convolution (scaledBump_smooth ε).continuous w

/-- The literal guarded circle test pairing is Borel for every fixed
positive mollifier scale; it makes no assumptions on a field sample. -/
theorem measurable_guarded_circle {U : Window} {ε : ℝ} (hε : 0<ε) :
    Measurable fun p : Fld U × ℂ × ℝ => if 0<p.2.2 ∧ closedBall p.2.1 (p.2.2+ε)⊆points U
      then p.1 (asTest U (circleKernel ε p.2)) else 0 := by
  let E : Set (ℂ × ℝ) := {p | 0<p.2 ∧ closedBall p.1 (p.2+ε)⊆points U}
  have hE : MeasurableSet E := (measurableSet_lt measurable_const measurable_snd).inter
    ((measurable_fst.prodMk (measurable_snd.add_const ε)) (measurableSet_ball_inside U.isOpen))
  have hgood (p : ℂ × ℝ) (hp : p∈E) :
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (circleKernel ε p) ∧ HasCompactSupport (circleKernel ε p) ∧ tsupport (circleKernel ε p)⊆points U := by
    refine ⟨circleKernel_smooth hε p,circleKernel_compact hε p,?_⟩
    have hs := circleKernel_support hε p
    rw [abs_of_pos hp.1] at hs
    exact hs.trans hp.2
  exact measurable_guarded_pairing hE (measurable_circleKernel ε) hgood

end IGBlueprint.Lib.N76_1CircleRead

#print axioms IGBlueprint.Lib.N76_1CircleRead.scaledBump_smooth
#print axioms IGBlueprint.Lib.N76_1CircleRead.circleKernel_support
#print axioms IGBlueprint.Lib.N76_1CircleRead.measurable_guarded_circle



/-! Exact mass, support and approximate-identity convergence of the
particular smooth radial exponential bump used by the frozen circle
reader. No alternative normalization or subsequence is introduced. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped Classical

namespace IGBlueprint.Lib.N76_1MollifierMass

open N76_1ReadBasics N76_1CircleRead

theorem scaledBump_nonneg {ε : ℝ} (hε : 0<ε) (z : ℂ) : 0≤scaledBump ε z := by
  unfold scaledBump
  apply div_nonneg
  · split_ifs <;> positivity
  · exact mul_nonneg radial_mollifier_normalizer.le (sq_nonneg ε)

/-- The denominator is precisely the planar integral of the rescaled
radial bump, including the two-dimensional Jacobian. -/
theorem scaledBump_integral {ε : ℝ} (hε : 0<ε) : ∫ z,scaledBump ε z=1 := by
  let f (z : ℂ) := if ‖z‖<1 then Real.exp (-(1-‖z‖^2)⁻¹) else 0
  have hC : 0<∫ z,f z := radial_mollifier_normalizer
  have he : scaledBump ε = fun z=>f (ε⁻¹ • z)/((∫ w,f w)*ε^2) := by
    funext z
    have hz : z/(ε:ℂ)=ε⁻¹ • z := by rw [Complex.real_smul,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]
    simp only [scaledBump,f,hz]
  rw [he,integral_div,Measure.integral_comp_inv_smul_of_nonneg (volume : Measure ℂ) f hε.le,
    Complex.finrank_real_complex,smul_eq_mul,mul_comm (ε^2),div_self (mul_ne_zero hC.ne' (pow_ne_zero _ hε.ne'))]

/-- At every center a continuous function is recovered by the actual
sequence of radial averages. This includes all positive radii once the
corresponding circle field has a continuous version. -/
theorem tendsto_scaledBump_integral {f : ℂ→ℝ} (hf : Continuous f) (z : ℂ) :
    Tendsto (fun n : ℕ=>∫ w,scaledBump ((n:ℝ)+1)⁻¹ w*f (z+w)) atTop (𝓝 (f z)) := by
  let ε (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
  have hε (n : ℕ) : 0<ε n := by positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε,Function.comp_apply,Nat.cast_add,Nat.cast_one] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
  apply Metric.tendsto_nhds.2
  intro η hη
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.1 hf.continuousAt (η/2) (half_pos hη)
  filter_upwards [hεlim.eventually (Iio_mem_nhds hδ)] with n hn
  let B := scaledBump (ε n)
  have hBc : Continuous B := (scaledBump_smooth _).continuous
  have hBk : HasCompactSupport B := scaledBump_compact (hε n)
  have hBi : Integrable B := hBc.integrable_of_hasCompactSupport hBk
  have hF : Continuous fun w=>B w*f (z+w) := hBc.mul (hf.comp (continuous_const.add continuous_id))
  have hFk : HasCompactSupport (fun w=>B w*f (z+w)) := hBk.mul_right
  have hFi : Integrable (fun w=>B w*f (z+w)) := hF.integrable_of_hasCompactSupport hFk
  have hbound : ∀ w,‖B w*(f (z+w)-f z)‖≤B w*(η/2) := by
    intro w
    have hB0 := scaledBump_nonneg (hε n) w
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg hB0]
    by_cases hw : ‖w‖≤ε n
    · have hdist : dist (z+w) z<δ := by rw [dist_eq_norm,add_sub_cancel_left];exact hw.trans_lt hn
      exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm,Real.norm_eq_abs] using (hclose hdist).le) hB0
    · have hBz : B w=0 := scaledBump_zero (hε n) (lt_of_not_ge hw)
      rw [hBz,zero_mul,zero_mul]
  have hm : ∫ w,B w=1 := scaledBump_integral (hε n)
  have he : (∫ w,B w*f (z+w))-f z = ∫ w,B w*(f (z+w)-f z) := by
    simp_rw [mul_sub]
    rw [integral_sub hFi (hBi.mul_const _),integral_mul_const,hm,one_mul]
  change dist (∫ w,B w*f (z+w)) (f z)<η
  rw [dist_eq_norm,he]
  have hc := norm_integral_le_of_norm_le (hBi.mul_const (η/2)) (ae_of_all _ hbound)
  rw [integral_mul_const,hm,one_mul] at hc
  exact hc.trans_lt (half_lt_self hη)

end IGBlueprint.Lib.N76_1MollifierMass

#print axioms IGBlueprint.Lib.N76_1MollifierMass.scaledBump_integral
#print axioms IGBlueprint.Lib.N76_1MollifierMass.tendsto_scaledBump_integral



/-! A continuous physical circle-field version with the exact raw
mollifier limits supplies the frozen local patch at every center, on a
common positive radius range for every compact set of centers. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N76_1CirclePatch

/-- The actual available circle data are the centers and positive radii
whose entire closed ball lies in the original window. -/
def circleDomain (U : Window) : Set (ℂ × ℝ) :=
  {p | 0<p.2 ∧ closedBall p.1 p.2⊆points U}

/-- The literal scalar choice keeps any genuine finite sequential limit. -/
theorem scalarLimit_eq {a : ℕ→ℝ} {v : ℝ} (h : Tendsto a atTop (𝓝 v)) : scalarLimit a=v := by
  unfold scalarLimit
  rw [dif_pos ⟨v,h⟩]
  exact tendsto_nhds_unique (Classical.choose_spec (show ∃ u,Tendsto a atTop (𝓝 u) from ⟨v,h⟩)) h

/-- The polynomial scales in the frozen encoding tend to zero. -/
theorem scales_limit : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
  simpa only [Function.comp_apply,Nat.cast_add,Nat.cast_one] using
    (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)

/-- Exact raw convergence on the available ball domain and continuity
there imply the fully quantified frozen `CirclePatch`. The guard is
proven eventually true, so the actual raw pairings are preserved. -/
theorem circlePatch_of_raw {U : Window} {h : Fld U} {Z : Set ℂ} {F : ℂ × ℝ→ℝ}
    (hZ : Z⊆points U) (hF : ContinuousOn F (circleDomain U))
    (hRaw : ∀ z r, (z,r)∈circleDomain U →
      Tendsto (fun n=>h (circleTest (U:=U) z r n)) atTop (𝓝 (F (z,r)))) : CirclePatch h Z := by
  intro K hKZ hK
  obtain ⟨ρ,hρ,hthick⟩ := hK.exists_thickening_subset_open U.isOpen (hKZ.trans hZ)
  let δ := ρ/2
  have hδ : 0<δ := half_pos hρ
  have hball (z : ℂ) (hz : z∈K) {r : ℝ} (hr : r<ρ) : closedBall z r⊆points U := by
    intro w hw
    exact hthick (mem_thickening_iff.2 ⟨z,hz,(mem_closedBall.1 hw).trans_lt hr⟩)
  have hdom : K ×ˢ Ioo 0 δ⊆circleDomain U := by
    rintro ⟨z,r⟩ ⟨hz,hr⟩
    exact ⟨hr.1,hball z hz (hr.2.trans (half_lt_self hρ))⟩
  have hEq (z : ℂ) (hz : z∈K) (r : ℝ) (hr : r∈Ioo 0 δ) : quantumCircle h z r=F (z,r) := by
    have he : (circleTerm h z r)=ᶠ[atTop] fun n=>h (circleTest (U:=U) z r n) := by
      filter_upwards [scales_limit.eventually (Iio_mem_nhds hδ)] with n hn
      unfold circleTerm
      exact if_pos ⟨hr.1,hball z hz (by change ((n:ℝ)+1)⁻¹<δ at hn;dsimp [δ] at hr hn;linarith [hr.2])⟩
    exact scalarLimit_eq ((hRaw z r (hdom ⟨hz,hr⟩)).congr' he.symm)
  refine ⟨δ,hδ,?_ ,?_⟩
  · exact (hF.mono hdom).congr fun p hp=>(hEq p.1 hp.1 p.2 hp.2)
  · intro z hz r hr
    refine ⟨(hdom ⟨hz,hr⟩).2,?_⟩
    rw [hEq z hz r hr]
    exact hRaw z r (hdom ⟨hz,hr⟩)

end IGBlueprint.Lib.N76_1CirclePatch

#print axioms IGBlueprint.Lib.N76_1CirclePatch.circlePatch_of_raw
