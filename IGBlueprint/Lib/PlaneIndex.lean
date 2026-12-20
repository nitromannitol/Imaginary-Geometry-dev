import IGBlueprint.RayFamilies

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped Real Classical

namespace IGBlueprint.Lib.PlaneTurn

open IGBlueprint

theorem addIndex_addIndex (e : PlaneRay) (i j : ℤ) :
    (e.addIndex i).addIndex j = e.addIndex (i + j) := by
  unfold PlaneRay.addIndex
  congr 1
  funext s
  push_cast
  ring

/-- Shifting the index commutes with the stopped sequence (the exit times read only `η`). -/
theorem sequence_addIndex (e : PlaneRay) (j : ℤ) :
    Ray.addIndex e.sequence j = (e.addIndex j).sequence := rfl

theorem measurable_planeRay_addIndex (j : ℤ) : Measurable fun e : PlaneRay => e.addIndex j := by
  set obs := fun a : PlaneRay =>
    (a.U, a.X, a.η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X))
  set G : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℂ) × Bool × Bool → (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℂ) × Bool × Bool :=
    fun t => (fun s => t.1 s + j * fullTurn, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2)
  have hG : Measurable G := by
    refine Measurable.prodMk ?_ measurable_snd
    exact measurable_pi_iff.2 fun s => ((measurable_pi_apply s).comp measurable_fst).add_const _
  have hcomp : obs ∘ (fun e : PlaneRay => e.addIndex j) = G ∘ obs := by
    funext a
    have hc : Continuous (fun s => a.U s + j * fullTurn) ↔ Continuous a.U :=
      ⟨fun h => by
        have h2 := h.sub (continuous_const (y := (j : ℝ) * fullTurn))
        convert h2 using 1
        funext s
        simp,
        fun h => h.add continuous_const⟩
    simp only [Function.comp_apply, obs, G, PlaneRay.addIndex, hc]
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap _ (MeasurableSpace.comap obs _) ≤ MeasurableSpace.comap obs _
  rw [MeasurableSpace.comap_comp, hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hG.comap_le

theorem measurable_ray_addIndex (j : ℤ) : Measurable fun γ : Ray => Ray.addIndex γ j :=
  measurable_pi_iff.2 fun n => (measurable_planeRay_addIndex j).comp (measurable_pi_apply n)

end IGBlueprint.Lib.PlaneTurn
