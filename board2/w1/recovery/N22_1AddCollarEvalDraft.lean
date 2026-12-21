import IGBlueprint.Lib.N22_1ObservedGaussianAdd
import IGBlueprint.Lib.N22_1CutCore

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2 LQGMetric InteractingSLE.GFF

/-- A full test can be split into an unobserved test and a genuine
collar test. Restore its conditional law by adding that observed
evaluation. -/
theorem given_gaussian_add_collarEval {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {U Y : Window} {H : Ω→Fld Y} {F : Ω→Fld U}
    (hH : Measurable H) (hF : Measurable F) [SigmaFinite (P.map H)]
    (g : Test Y) (φ f : Test U) (hφ : φ=f+testIncl Y U g)
    (hObs : ∀ x,H x g=F x (testIncl Y U g))
    {r : Fld Y→ℝ} (hr : Measurable r) {v : ℝ≥0}
    (h : Given P H (fun x=>F x f) (fun y=>gaussianReal (r y) v)) :
    Given P H (fun x=>F x φ) (fun y=>gaussianReal (r y+y g) v) := by
  have h' := given_gaussian_add_observed hH ((measurable_distOn_apply f).comp hF)
    hr (measurable_distOn_apply g) h
  have he : (fun x=>F x φ)=fun x=>F x f+H x g := by
    funext x
    rw [hφ,map_add,hObs]
  exact he.symm ▸ h'

end IGBlueprint.Lib.N22_1
