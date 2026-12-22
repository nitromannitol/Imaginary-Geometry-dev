import IGBlueprint.Marks
import IGBlueprint.Lib.N20_0PlaneMeas

/-!
# Forgetting the marks is measurable
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib

theorem measurable_forget : Measurable PlaneRay.forget := by
  refine measurable_comap_iff.2 ?_
  have hd : Measurable fun a : PlaneRay => decide (Continuous a.U ∧ Continuous a.η) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (comap_measurable fun a : PlaneRay =>
        (a.U, a.X, a.η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X))))))
  exact N20_0.measurable_planeU.prodMk (measurable_const.prodMk (N20_0.measurable_planeη.prodMk
    (hd.prodMk (measurable_const (a := decide (Continuous fun _ : ℝ => (0 : ℝ)))))))

theorem measurable_markless (p : Seed) : Measurable (markless p) :=
  (measurable_forget.comp measurable_fst).prodMk measurable_snd

end IGBlueprint.Lib.N21_3Fin
