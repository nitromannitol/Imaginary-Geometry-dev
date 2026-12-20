import IGBlueprint.PlaneGrowth

/-! Continuous plane rays and their coordinate sigma-field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N24_5
open IGBlueprint

/-- Rays with continuous coordinates. -/
def Good : Set PlaneRay := {a | Continuous a.U ∧ Continuous a.η ∧ Continuous a.X}

theorem measurable_obs : Measurable fun a : PlaneRay =>
    (a.U, a.X, a.η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X)) :=
  Measurable.of_comap_le le_rfl

theorem measurable_rayU (t : ℝ) : Measurable fun a : PlaneRay => a.U t :=
  (measurable_pi_apply t).comp (measurable_fst.comp measurable_obs)

theorem measurable_rayX (t : ℝ) : Measurable fun a : PlaneRay => a.X t :=
  (measurable_pi_apply t).comp (measurable_fst.comp (measurable_snd.comp measurable_obs))

theorem measurable_rayη (t : ℝ) : Measurable fun a : PlaneRay => a.η t :=
  (measurable_pi_apply t).comp
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_obs)))

theorem measurableSet_good : MeasurableSet Good := by
  have h1 : Measurable fun a : PlaneRay => decide (Continuous a.U ∧ Continuous a.η) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      measurable_obs)))
  have h2 : Measurable fun a : PlaneRay => decide (Continuous a.X) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      measurable_obs)))
  have e : Good = (fun a : PlaneRay => decide (Continuous a.U ∧ Continuous a.η)) ⁻¹' {true} ∩
      (fun a : PlaneRay => decide (Continuous a.X)) ⁻¹' {true} := by
    ext a
    simp only [Good, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_singleton_iff,
      decide_eq_true_eq, and_assoc]
  rw [e]
  exact (h1 (measurableSet_singleton true)).inter (h2 (measurableSet_singleton true))

end IGBlueprint.Lib.N24_5
