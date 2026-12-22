import IGBlueprint.Lib.N32_1FinDefs
import IGBlueprint.Lib.CurveMeas

/-!
# Node 32.1, the step `CodeStep`

`codeStep`: the order which is read from the winding of the walks about the seeds is a Borel function of the stopped geometries
of both families. The limit of the stopped geometries, the tree join, the join of two curves and the set of curves of a given
winding number are Borel on the whole space of curves (`CurveMeas`), so no input has to be excluded.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N32_1Fin

open IGBlueprint IGBlueprint.Lib

theorem measurable_lim (i : ℕ) : Measurable fun Z : ℕ → OpenPath => lim Z i :=
  CurveMeas.measurable_limitCurve.comp (measurable_pi_apply i)

/-- The walk of the code. -/
theorem measurable_codeWalk (i j : ℕ) : Measurable fun q : (ℕ → OpenPath) × (ℕ → OpenPath) =>
    ((lim q.1 i).joinPath (lim q.1 j)).join ((lim q.2 j).joinPath (lim q.2 i)) :=
  CurveMeas.measurable_join.comp
    ((CurveMeas.measurable_joinPath.comp
      (((measurable_lim i).comp measurable_fst).prodMk ((measurable_lim j).comp measurable_fst))).prodMk
    (CurveMeas.measurable_joinPath.comp
      (((measurable_lim j).comp measurable_snd).prodMk ((measurable_lim i).comp measurable_snd))))

/-- **The order is a Borel function of the geometries of both families.** -/
theorem codeStep : CodeStep := by
  intro z
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => measurable_to_bool ?_
  have e : (fun q : (ℕ → OpenPath) × (ℕ → OpenPath) => code z q.1 q.2 i j) ⁻¹' {true} =
      {_q | i ≠ j} ∩ ⋃ a : ℕ, {_q | a ≠ i ∧ a ≠ j} ∩ {q |
        (((lim q.1 i).joinPath (lim q.1 j)).join ((lim q.2 j).joinPath (lim q.2 i))).winds (z a) (-1)} := by
    ext q
    simp only [mem_preimage, mem_singleton_iff, code, decide_eq_true_eq, mem_inter_iff, mem_iUnion, mem_ofPred_eq, and_assoc]
  rw [e]
  exact (MeasurableSet.const _).inter (MeasurableSet.iUnion fun a => (MeasurableSet.const _).inter
    (measurable_codeWalk i j (CurveMeas.measurableSet_winds (z a) (-1))))

end IGBlueprint.Lib.N32_1Fin
