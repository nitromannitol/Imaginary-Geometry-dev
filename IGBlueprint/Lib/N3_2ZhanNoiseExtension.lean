import IGBlueprint.Lib.N3_2ZhanActualGenerator
import InteractingSLE.Spec.ZhanGT4.DualSeedImagePredictable

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N3_2
open scoped Classical
open InteractingSLE InteractingSLE.ZhanGT4 InteractingSLE.Girsanov

/-- The continuous extended correction is the stopped stochastic
noise of the genuine log-density on positive times. Its value at zero
is irrelevant to the Itô integral, while the stopped process is
Riemann regular on every bounded interval. -/
theorem actual_intermediate_noise {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {k : ℝ} (hk : 0<k)
    {S : Ω→ℝ≥0} (hS : IsStoppingTime 𝓕 fun ω=>(S ω:WithTop ℝ≥0))
    {q : Ω→ℝ→ℝ} {Lx : Ω→ℝ→ℝ} {C : ℝ} (hC : 0≤C)
    (hb : ∀ ω t,0<t→t≤S ω→|q ω t|≤C)
    (hc : ∀ ω,ContinuousOn (q ω) (Icc (0:ℝ) (S ω)))
    (hm : ∀ u : ℝ≥0,Measurable[𝓕 u] ({ω|u≤S ω}.indicator fun ω=>q ω u))
    (he : ∀ ω t,0<t→t≤S ω→k*Lx ω t=q ω t) :
    let θ := positiveStopped (fun u ω=> -q ω u/Real.sqrt k) S
    (∀ u ω,θ u ω=if 0<u ∧ u≤S ω then -Real.sqrt k*Lx ω u else 0) ∧
      (∀ u ω,|θ u ω|≤C/Real.sqrt k) ∧
      IsStronglyPredictable 𝓕 θ ∧ IsRiemannRegular P θ := by
  intro θ
  have hs := Real.sqrt_pos.2 hk
  have hs2 := Real.sq_sqrt hk.le
  have hqC : ∀ ω,ContinuousOn (fun u : ℝ≥0=> -q ω u/Real.sqrt k) (Ioc 0 (S ω)) := by
    intro ω
    exact (((hc ω).comp NNReal.continuous_coe.continuousOn
      (fun u hu=>⟨u.coe_nonneg,hu.2⟩)).neg).div_const _
  have hqm (u : ℝ≥0) : Measurable[𝓕 u] ({ω|u≤S ω}.indicator fun ω=> -q ω u/Real.sqrt k) := by
    convert ((hm u).neg.div_const (Real.sqrt k)) using 1
    funext ω
    by_cases h : u≤S ω <;> simp [h]
  refine ⟨?_,?_,isStronglyPredictable_positiveStopped 𝓕 hqm hqC,
    isRiemannRegular_positiveStopped P hqC⟩
  · intro u ω
    by_cases h : 0<u ∧ u≤S ω
    · simp only [θ,positiveStopped,h,ite_true]
      rw [←he ω u (NNReal.coe_pos.2 h.1) h.2]
      field_simp [hs.ne']
      nlinarith
    · simp [θ,positiveStopped,h]
  · intro u ω
    by_cases h : 0<u ∧ u≤S ω
    · simp only [θ,positiveStopped,h,ite_true,abs_div,abs_neg,abs_of_pos hs]
      exact div_le_div_of_nonneg_right (hb ω u (NNReal.coe_pos.2 h.1) h.2) hs.le
    · simp only [θ,positiveStopped,h,ite_false,abs_zero]
      positivity

end IGBlueprint.Lib.N3_2
