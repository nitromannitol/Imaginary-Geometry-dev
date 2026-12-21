import IGBlueprint.Laws
import QuantumZipper.Proofs.LQG.GoodSample
import Mathlib.MeasureTheory.Integral.Prod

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
