import IGBlueprint.Lib.N76_1ScalarReadings
import IGBlueprint.Lib.N76_1WeightedReader

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal
namespace IGBlueprint.Lib.N76_1Readings
open N76_1WeightedReader
private theorem areaWeight (U : Window) (γ ε : ℝ) :
    Measurable fun p : Fld U × ℂ => ε^(γ^2/2)*Real.exp (γ*quantumCircle p.1 p.2 ε) :=
  (Real.measurable_exp.comp (((measurable_quantumCircle U).comp
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).const_mul γ)).const_mul _

private theorem lineWeight (U : Window) (γ ε : ℝ) :
    Measurable fun p : Fld U × ℝ => ε^(γ^2/4)*Real.exp (γ*quantumCircle p.1 (p.2:ℂ) ε/2) :=
  (Real.measurable_exp.comp ((((measurable_quantumCircle U).comp
    (measurable_fst.prodMk ((Complex.continuous_ofReal.measurable.comp measurable_snd).prodMk
      measurable_const))).const_mul γ).div_const 2)).const_mul _

private theorem stripWeight (γ ε : ℝ) :
    Measurable fun p : Fld quantumStrip × ℝ => ε^(γ^2/4)*Real.exp (γ*inwardAverage p.1 p.2 ε/2) :=
  (Real.measurable_exp.comp (((measurable_inwardAverage.comp
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).const_mul γ).div_const 2)).const_mul _


theorem measurable_areaApprox (U : Window) (γ ε : ℝ) : Measurable (fun h : Fld U=>localArea γ h ε) := by
  let P : Measure ℂ := volume.restrict {z : ℂ | closedBall z ε⊆points U}
  let w (p : Fld U × ℂ) : ℝ := ε^(γ^2/2)*Real.exp (γ*quantumCircle p.1 p.2 ε)
  have hw : Measurable w := areaWeight U γ ε
  have h : Measurable (fun a : Fld U=>weight P (fun z=>w (a,z))) := measurable_weight hw
  exact h

theorem measurable_areaIntegral (U : Window) (γ ε : ℝ) (hε : 0≤ε) {f : ℂ→ℝ} (hf : Measurable f) :
    Measurable (fun h : Fld U=>∫ x,f x∂(localArea γ h ε)) := by
  let P : Measure ℂ := volume.restrict {z : ℂ | closedBall z ε⊆points U}
  let w (p : Fld U × ℂ) : ℝ := ε^(γ^2/2)*Real.exp (γ*quantumCircle p.1 p.2 ε)
  have hw : Measurable w := areaWeight U γ ε
  have hw0 (p : Fld U × ℂ) : 0≤w p := mul_nonneg (Real.rpow_nonneg hε _) (Real.exp_pos _).le
  have h : Measurable (fun a : Fld U=>∫ z,f z∂weight P (fun x=>w (a,x))) :=
    measurable_weight_integral hw hw0 hf
  exact h

theorem measurable_lineApprox (U : Window) (γ ε : ℝ) (I : Set ℝ) : Measurable (fun h : Fld U=>localLength γ I h ε) := by
  let P : Measure ℝ := volume.restrict {x∈I | closedBall (x:ℂ) ε⊆points U}
  let w (p : Fld U × ℝ) : ℝ := ε^(γ^2/4)*Real.exp (γ*quantumCircle p.1 (p.2:ℂ) ε/2)
  have hw : Measurable w := lineWeight U γ ε
  have h : Measurable (fun a : Fld U=>weight P (fun z=>w (a,z))) := measurable_weight hw
  exact h

theorem measurable_lineIntegral (U : Window) (γ ε : ℝ) (I : Set ℝ) (hε : 0≤ε) {f : ℝ→ℝ} (hf : Measurable f) :
    Measurable (fun h : Fld U=>∫ x,f x∂(localLength γ I h ε)) := by
  let P : Measure ℝ := volume.restrict {x∈I | closedBall (x:ℂ) ε⊆points U}
  let w (p : Fld U × ℝ) : ℝ := ε^(γ^2/4)*Real.exp (γ*quantumCircle p.1 (p.2:ℂ) ε/2)
  have hw : Measurable w := lineWeight U γ ε
  have hw0 (p : Fld U × ℝ) : 0≤w p := mul_nonneg (Real.rpow_nonneg hε _) (Real.exp_pos _).le
  have h : Measurable (fun a : Fld U=>∫ z,f z∂weight P (fun x=>w (a,x))) :=
    measurable_weight_integral hw hw0 hf
  exact h

theorem measurable_stripApprox (γ ε : ℝ) : Measurable (fun h : Fld quantumStrip=>weight (volume : Measure ℝ) (fun x=>ε^(γ^2/4)*Real.exp (γ*inwardAverage h x ε/2))) := by
  let P : Measure ℝ := volume
  let w (p : Fld quantumStrip × ℝ) : ℝ := ε^(γ^2/4)*Real.exp (γ*inwardAverage p.1 p.2 ε/2)
  have hw : Measurable w := stripWeight γ ε
  have h : Measurable (fun a : Fld quantumStrip=>weight P (fun z=>w (a,z))) := measurable_weight hw
  exact h

theorem measurable_stripIntegral (γ ε : ℝ) (hε : 0≤ε) {f : ℝ→ℝ} (hf : Measurable f) :
    Measurable (fun h : Fld quantumStrip=>∫ x,f x∂(weight (volume : Measure ℝ) (fun x=>ε^(γ^2/4)*Real.exp (γ*inwardAverage h x ε/2)))) := by
  let P : Measure ℝ := volume
  let w (p : Fld quantumStrip × ℝ) : ℝ := ε^(γ^2/4)*Real.exp (γ*inwardAverage p.1 p.2 ε/2)
  have hw : Measurable w := stripWeight γ ε
  have hw0 (p : Fld quantumStrip × ℝ) : 0≤w p := mul_nonneg (Real.rpow_nonneg hε _) (Real.exp_pos _).le
  have h : Measurable (fun a : Fld quantumStrip=>∫ z,f z∂weight P (fun x=>w (a,x))) :=
    measurable_weight_integral hw hw0 hf
  exact h

end IGBlueprint.Lib.N76_1Readings
#print axioms IGBlueprint.Lib.N76_1Readings.measurable_areaApprox
#print axioms IGBlueprint.Lib.N76_1Readings.measurable_areaIntegral
#print axioms IGBlueprint.Lib.N76_1Readings.measurable_lineApprox
#print axioms IGBlueprint.Lib.N76_1Readings.measurable_lineIntegral
#print axioms IGBlueprint.Lib.N76_1Readings.measurable_stripApprox
#print axioms IGBlueprint.Lib.N76_1Readings.measurable_stripIntegral
