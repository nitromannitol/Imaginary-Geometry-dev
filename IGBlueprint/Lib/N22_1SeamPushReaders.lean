import IGBlueprint.Lib.N22_1FullSeamScalar
import IGBlueprint.Lib.N22_1MarkovCore

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open InteractingSLE.GFF LQGMetric
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2

/-- Scalar comparisons proved on the actual Gaussian source samples
descend to the common retained window. -/
theorem given_reader_push_retained {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {U A Y E : Window} (hAU : A≤U) (hYA : Y≤A) (hEA : E≤A)
    {F : Ω→Fld U} (hF : Measurable F)
    (φ : Test E) {r : Fld Y→ℝ} (hr : Measurable r) {v : ℝ≥0}
    (h : Given P (restrictDist Y∘F) (fun x=>restrictDist E (F x) φ) (fun y=>gaussianReal (r y) v)) :
    Given (P.map (restrictDist A∘F)) (restrictDist Y) (fun T=>restrictDist E T φ)
      (fun y=>gaussianReal (r y) v) := by
  let I := restrictDist A∘F
  have hI : Measurable I := (measurable_restrictDist A).comp hF
  have hR : restrictDist Y∘I=restrictDist Y∘F := by
    funext x
    exact InteractingSLE.GFF.restrictDist_restrictDist hYA hAU _
  have hV : (fun T : Fld A=>restrictDist E T φ)∘I=fun x=>restrictDist E (F x) φ := by
    funext x
    change restrictDist E (restrictDist A (F x)) φ=_
    rw [InteractingSLE.GFF.restrictDist_restrictDist hEA hAU]
  exact N20_0.given_map_of_comp hI (measurable_restrictDist Y).aemeasurable
    ((measurable_distOn_apply φ).comp (measurable_restrictDist E)).aemeasurable
    (measurable_gaussianReal.comp (hr.prodMk measurable_const)) (by rwa [hR,hV])

end IGBlueprint.Lib.N22_1
