import IGBlueprint.Lib.N21_3Chart
import IGBlueprint.Lib.N20_0PlaneMeas
import IGBlueprint.Lib.N24_5RayCore

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Metric Set Topology
open TopologicalSpace (NonemptyCompacts)

namespace IGBlueprint.Lib.N29_2

open IGBlueprint

attribute [local instance] N21_3.ncSigma N21_3.ncBorel

/-- The reciprocal exterior chart at a fixed capacity cut has a Borel readout on generated
geometry. The compact hull is decoded directly from the rational tip observations. -/
theorem exists_measurable_recip_from_compact_trace (s : ℝ) :
    ∃ F : (ℝ → ℂ) → ℂ → ℂ, Measurable F ∧
      (∀ η η' : ℝ → ℂ, EqOn η η' (Iic s) → F η = F η') ∧
      ∀ e : PlaneRay, N21_3.GoodRay e → reciprocalDisk (e.trace s) s (e.inv s) → ∀ z ∈ D, F e.η z = N21_3.recipChart (e.inv s) z := by
  let grid (η : ℝ → ℂ) (n : ℕ) := N21_3.finNC fun i : Fin (n+1) => η (N21_3.tq s i)
  let hull (η : ℝ → ℂ) : NonemptyCompacts ℂ := limUnder atTop (grid η)
  have hgrid (n : ℕ) : Measurable fun η : ℝ → ℂ => grid η n :=
    (N21_3.continuous_finNC _).measurable.comp
      (measurable_pi_iff.2 fun i => measurable_pi_apply (N21_3.tq s i))
  have hHullMeas : Measurable hull :=
    (StronglyMeasurable.limUnder fun n => (hgrid n).stronglyMeasurable).measurable
  have hHull {e : PlaneRay} (hgood : N21_3.GoodRay e) : (hull e.η : Set ℂ) = e.trace s := by
    have hclosed := N21_3.isClosed_trace e s hgood.2 hgood.1.continuousOn
    rw [show hull e.η = N21_3.hullNC e s from (N21_3.tendsto_gridNC hgood s).limUnder_eq,
      N21_3.coe_hullNC hgood s, hclosed.closure_eq]
  have hex (z : ℂ) : ∃ ψ : NonemptyCompacts ℂ → ℂ, Measurable ψ ∧
      ∀ K ∈ N21_3.chartSet s, z ∈ D → ψ K = N21_3.chartFn s z K := by
    by_cases hz : z ∈ D
    · obtain ⟨ψ, hm, he⟩ := N21_3.exists_measurable_chartFn s hz
      exact ⟨ψ, hm, fun K hK _ => he K hK⟩
    · exact ⟨fun _ => 0, measurable_const, fun _ _ h => (hz h).elim⟩
  choose ψ hm he using hex
  refine ⟨fun η z => ψ z (hull η), Measurable.of_eval (fun z => (hm z).comp hHullMeas), ?_, ?_⟩
  · intro η η' heq
    have hg : grid η = grid η' := by
      funext n
      apply congrArg N21_3.finNC
      funext i
      exact heq (N21_3.tq_le s i)
    have hh : hull η = hull η' := congrArg (fun g => limUnder atTop g) hg
    simp only [hh]
  · intro e hgood hrec z hz
    have hmem : hull e.η ∈ N21_3.chartSet s := by
      change (0 : ℂ) ∈ (hull e.η : Set ℂ) ∧ reciprocalDisk (hull e.η : Set ℂ) s (exteriorInverse (hull e.η : Set ℂ) s)
      rw [hHull hgood]
      exact ⟨N24_5Ray.zero_mem_trace e s, hrec⟩
    change ψ z (hull e.η) = _
    rw [he z (hull e.η) hmem hz, N21_3.chartFn, hHull hgood]
    rfl

theorem exists_measurable_recip_from_trace (s : ℝ) :
    ∃ F : (ℝ → ℂ) → ℂ → ℂ, Measurable F ∧
      (∀ η η' : ℝ → ℂ, EqOn η η' (Iic s) → F η = F η') ∧
      ∀ e : PlaneRay, e.generated → ∀ z ∈ D, F e.η z = N21_3.recipChart (e.inv s) z := by
  obtain ⟨F,hF,hcausal,h⟩ := exists_measurable_recip_from_compact_trace s
  exact ⟨F,hF,hcausal,fun e he => h e
    ⟨N24_5Ray.continuous_eta he,(he s).1⟩ (N24_5Ray.atTip_of_generated he s).1⟩

/-- The reciprocal exterior chart at a fixed capacity cut has a Borel readout on generated
geometry. The compact hull is decoded directly from the rational tip observations. -/
theorem exists_measurable_recip_atCut (s : ℝ) :
    ∃ F : PlaneRay → ℂ → ℂ, Measurable F ∧
      ∀ e : PlaneRay, e.generated → ∀ z ∈ D, F e z = N21_3.recipChart (e.inv s) z := by
  obtain ⟨G,hG,-,h⟩ := exists_measurable_recip_from_trace s
  exact ⟨fun e => G e.η,hG.comp N20_0.measurable_planeη,h⟩

end IGBlueprint.Lib.N29_2
