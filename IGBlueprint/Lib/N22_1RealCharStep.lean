import IGBlueprint.Lib.N21_3FourierStep
import IGBlueprint.Lib.N21_2
import IGBlueprint.Lib.RadialFlow
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import IGBlueprint.Lib.N24_4Determine

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib.N24_4 N21_3

theorem real_weight_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Ω→ℝ} (hF : Measurable F)
    {w : Ω→ℝ} (hw : Integrable w P)
    (h : ∀ n : ℝ,(∫ x,cis (n*F x)*(w x:ℂ) ∂P)=0)
    {A : Set ℝ} (hA : MeasurableSet A) :
    ∫ x in F ⁻¹' A,w x ∂P=0 := by
  let μ := P.withDensity fun x=>ENNReal.ofReal (w x+|w x|)
  let ν := P.withDensity fun x=>ENNReal.ofReal |w x|
  haveI : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal (hw.add hw.abs).2
  haveI : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hw.abs.2
  have h0 (x : Ω) : 0≤w x+|w x| := by linarith [neg_le_abs (w x)]
  have key (g : Ω→ℂ) (hg : Measurable g) (hb : ∀ x,‖g x‖≤1) :
      (∫ x,g x ∂μ)=(∫ x,g x*(w x:ℂ) ∂P)+∫ x,g x ∂ν := by
    rw [show μ=P.withDensity _ from rfl,show ν=P.withDensity _ from rfl,
      weighted_integral (w:=fun x=>w x+|w x|) (hw.add hw.abs) h0,weighted_integral (w:=fun x=>|w x|) hw.abs (fun _=>abs_nonneg _) ]
    simp only [Complex.ofReal_add,mul_add]
    exact integral_add (hw.ofReal.bdd_mul hg.aestronglyMeasurable (.of_forall hb))
      (hw.abs.ofReal.bdd_mul hg.aestronglyMeasurable (.of_forall hb))
  have he : μ.map F=ν.map F := by
    apply Measure.ext_of_charFun
    funext n
    simp only [charFun_apply_real]
    have he (x : ℝ) : Complex.exp ((n:ℂ)*(x:ℂ)*I)=cis (n*x) := by unfold cis;push_cast;rfl
    simp_rw [he]
    rw [integral_map hF.aemeasurable (show Continuous (fun z : ℝ=>cis (n*z)) from N21_2.continuous_cis.comp (continuous_const.mul continuous_id)).aestronglyMeasurable,
      integral_map hF.aemeasurable (show Continuous (fun z : ℝ=>cis (n*z)) from N21_2.continuous_cis.comp (continuous_const.mul continuous_id)).aestronglyMeasurable,
      key (fun x=>cis (n*F x)) (N21_2.continuous_cis.measurable.comp (measurable_const.mul hF)) (fun x=>by rw [IGBlueprint.Lib.norm_cis]),h n,zero_add]
  let g (x : Ω) : ℂ := A.indicator (fun _=>1) (F x)
  have hg : Measurable g := (measurable_const.indicator hA).comp hF
  have hb (x : Ω) : ‖g x‖≤1 := by by_cases hx : F x∈A <;> simp [g,hx]
  have hk := key g hg hb
  have hEq : (∫ x,g x ∂μ)=∫ x,g x ∂ν := by
    rw [← integral_map hF.aemeasurable (measurable_const.indicator hA).aestronglyMeasurable,
      ← integral_map hF.aemeasurable (measurable_const.indicator hA).aestronglyMeasurable,he]
  have hz : (∫ x,g x*(w x:ℂ) ∂P)=0 := by rw [hEq] at hk;exact add_right_cancel (hk.symm.trans (zero_add _).symm)
  have hg' : (fun x=>g x*(w x:ℂ))=(F ⁻¹' A).indicator (fun x=>(w x:ℂ)) := by
    funext x
    by_cases hx : F x∈A <;> simp [g,hx]
  rw [hg',integral_indicator (hF hA)] at hz
  change (∫ x,(w x:ℂ) ∂P.restrict (F ⁻¹' A))=0 at hz
  have hcast := Complex.ofRealCLM.integral_comp_comm (μ:=P.restrict (F ⁻¹' A)) (φ:=w) hw.integrableOn
  simp only [Complex.ofRealCLM_apply] at hcast
  rw [hz] at hcast
  exact Complex.ofReal_eq_zero.mp hcast.symm

theorem condExp_eq_of_real_char_step {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P]  {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {F : Ω→ℝ} (hF : @Measurable Ω (ℝ) mΩ _ F)
    {v w : Ω→ℝ} (hv : Integrable v P) (hw : Integrable w P)
    (hwm : StronglyMeasurable[G] w)
    (h : ∀ n : ℝ,P[fun x=>cis (n*F x)*((v x-w x:ℝ):ℂ) | G]=ᵐ[P] 0) :
    P[v | G ⊔ observed F]=ᵐ[P] w := by
  apply @condExp_eq_of_intersections Ω mΩ P _ G (observed F) hG hF.comap_le v w hv hw hwm
  intro A B hA hB
  obtain ⟨C,hC,rfl⟩ := hB
  have hAi : MeasurableSet[mΩ] A := hG _ hA
  let Q := P.restrict A
  have hint : Integrable (fun x=>v x-w x) Q := (hv.sub hw).integrableOn
  have hz : ∀ n : ℝ,(∫ x,cis (n*F x)*((v x-w x:ℝ):ℂ) ∂Q)=0 := by
    intro n
    have hfn : @Measurable Ω ℂ mΩ _ (fun x=>cis (n*F x)) := N21_2.continuous_cis.measurable.comp (measurable_const.mul hF)
    have hXi : Integrable (fun x=>cis (n*F x)*((v x-w x:ℝ):ℂ)) P :=
      (hv.sub hw).ofReal.bdd_mul hfn.aestronglyMeasurable (ae_of_all P (fun x=>show ‖cis (n*F x)‖≤(1:ℝ) by rw [IGBlueprint.Lib.norm_cis]))
    change ∫ x in A,cis (n*F x)*((v x-w x:ℝ):ℂ) ∂P=0
    rw [← setIntegral_condExp hG hXi hA,integral_congr_ae (ae_restrict_of_ae (h n))]
    simp
  have hh := @real_weight_zero Ω mΩ Q F hF (fun x=>v x-w x) hint hz C hC
  change ∫ x,(v x-w x) ∂(P.restrict A).restrict (F ⁻¹' C)=0 at hh
  rw [Measure.restrict_restrict (hF hC),inter_comm] at hh
  exact hh

end IGBlueprint.Lib.N22_1
