import IGBlueprint.Lib.N21_3Wrap
import IGBlueprint.Lib.N24_4Determine

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint.Lib.N24_4

/-- A real integrable weight is invisible to a circle observation if all its
weighted Fourier coefficients vanish. -/
theorem circle_weight_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℝ} [Fact (0<r)] {F : Ω→AddCircle r} (hF : Measurable F)
    {w : Ω→ℝ} (hw : Integrable w P)
    (h : ∀ n : ℤ,(∫ x,fourier n (F x)*(w x:ℂ) ∂P)=0)
    {A : Set (AddCircle r)} (hA : MeasurableSet A) :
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
    apply measure_eq_of_fourier
    intro n
    rw [integral_map hF.aemeasurable (fourier n).continuous.aestronglyMeasurable,
      integral_map hF.aemeasurable (fourier n).continuous.aestronglyMeasurable,
      key (fun x=>fourier n (F x)) ((fourier n).continuous.measurable.comp hF) (fun x=>by simp),h n,zero_add]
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

end IGBlueprint.Lib.N21_3
