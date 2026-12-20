import IGBlueprint.Lib.N21_3BrownianTrig
import IGBlueprint.Lib.N21_3TwistCross

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem real_cross_step_error {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)} {B : ℝ≥0→Ω→ℝ}
    (hB : IsFilteredBrownianReal F B P) {s t : ℝ≥0} (hst : s≤t)
    {A : Set Ω} (hA : MeasurableSet[F s] A) {m₀ m₁ c₀ c₁ : Ω→ℝ}
    (hm₀ : Measurable[F s] m₀) (hc₀ : Measurable[F s] c₀)
    (hm₁ : Measurable m₁) (hc₁ : Measurable c₁)
    {K D w : ℝ} (hK : 0≤K) (hD : 0≤D) (hw : w≠0)
    (hb : ∀ᵐ x∂P.restrict A,|m₀ x|≤K ∧ |m₁ x|≤K ∧ |c₀ x|≤K ∧ |c₁ x|≤K ∧ |c₀ x-c₁ x|≤D*((t:ℝ)-s))
    (hTw : (∫ x in A,cexp (I*((w*(B t x-B s x):ℝ):ℂ))*(I*(m₁ x:ℂ)-(w*c₁ x:ℝ))∂P)=
       (Real.exp (-(w^2*((t:ℝ)-s))/2):ℂ)*∫ x in A,I*(m₀ x:ℂ)-(w*c₀ x:ℝ)∂P) :
    |(∫ x in A,(m₁ x-m₀ x)*(B t x-B s x)∂P)-(∫ x in A,c₀ x-c₁ x∂P)|≤
      (2*K*w^2/6*(∫ y,|y|^3∂gaussianReal 0 1)+D*|w| *(∫ y,|y|^1∂gaussianReal 0 1))*(Real.sqrt ((t:ℝ)-s))^3 := by
  let μ := P.restrict A
  have hm₀' := hm₀.mono (F.le s) le_rfl
  have hc₀' := hc₀.mono (F.le s) le_rfl
  have h₀ : Integrable m₀ μ := Integrable.of_bound hm₀'.aestronglyMeasurable K (hb.mono fun x hx=>by simpa [Real.norm_eq_abs] using hx.1)
  have h₁ : Integrable m₁ μ := Integrable.of_bound hm₁.aestronglyMeasurable K (hb.mono fun x hx=>by simpa [Real.norm_eq_abs] using hx.2.1)
  have h₂ : Integrable c₀ μ := Integrable.of_bound hc₀'.aestronglyMeasurable K (hb.mono fun x hx=>by simpa [Real.norm_eq_abs] using hx.2.2.1)
  have h₃ : Integrable c₁ μ := Integrable.of_bound hc₁.aestronglyMeasurable K (hb.mono fun x hx=>by simpa [Real.norm_eq_abs] using hx.2.2.2.1)
  have hn : Measurable (fun x=>B t x-B s x) := ((hB.2.1 t).mono (F.le t) le_rfl).sub ((hB.2.1 s).mono (F.le s) le_rfl)
  have hEq := twist_cross_eq hw h₀ h₁ h₂ h₃ hn hTw
    (brownian_weighted_trig hB hst hA hm₀ w).1 (brownian_weighted_trig hB hst hA hc₀ w).2
  exact cross_increment_error (F.le s A hA) (hm₁.sub hm₀') (hc₀'.sub hc₁) hn
    (sub_nonneg.2 (NNReal.coe_le_coe.2 hst)) (by positivity) hD hw (filtered_brownian_increment_law hB hst)
    (hb.mono fun x hx=>(abs_sub _ _).trans (by linarith [hx.1,hx.2.1])) (hb.mono fun x hx=>hx.2.2.2.2) hEq

end IGBlueprint.Lib.N21_3
