import IGBlueprint.Lib.N27_4_ChartPrefix
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N1_1LiftMeas

/-! A fixed read chart is read back measurably on the real line, and its values on the closed half
plane are a measurable function (Node 27.4, card 97). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem measurable_bank_reader {g : SphereMap} (hg : IsReadChart g) :
    ∃ L : Sph → ℝ, Measurable L ∧ ∀ z : ℝ, L (g (realPt z)) = z := by
  have hcl : ∀ z : ℝ, realPt z ∈ closure half := fun z =>
    N1_1.pt_mem_cl (by rw [Complex.ofReal_im])
  have hb : Continuous fun z : ℝ => g (realPt z) :=
    hg.cont.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) hcl
  have hi : Function.Injective fun z : ℝ => g (realPt z) := fun x y h =>
    Complex.ofReal_injective (OnePoint.coe_injective (hg.inj (hcl x) (hcl y) h))
  obtain ⟨L, hL, hLe⟩ := (hb.measurableEmbedding hi).exists_measurable_extend measurable_id
    (fun _ => ⟨(0 : ℝ)⟩)
  exact ⟨L, hL, fun z => congrFun hLe z⟩

theorem measurable_chart_coordinate {g : SphereMap} (hg : IsReadChart g) :
    ∃ L : ℂ → ℂ, Measurable L ∧ ∀ z : ℂ, 0 ≤ z.im → L z = value (g (pt z)) := by
  have hG : Measurable ((closure half).piecewise g fun _ => pole) :=
    hg.cont.measurable_piecewise continuousOn_const
      (isClosed_closure (s := half)).measurableSet
  have hpt : Measurable pt := (OnePoint.continuous_coe : Continuous pt).measurable
  refine ⟨fun z => value ((closure half).piecewise g (fun _ => pole) (pt z)),
    N1_1.measurable_value.comp (hG.comp hpt), fun z hz => ?_⟩
  exact congrArg value (piecewise_eq_of_mem _ _ _ (N1_1.pt_mem_cl hz))

end IGBlueprint.Lib.N27_4
