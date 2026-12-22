import IGBlueprint.Lib.N26_3_ProductCost
import IGBlueprint.Lib.N26_3_MeanCost

/-! 26.3: the phase of a finite sum of tests is nearly a reading if every summand is. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem sum_cost {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {U : Window} {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → X}
    {h : Ω → Fld U} (hz : AEMeasurable Z P) (hh : AEMeasurable h P)
    {s : Finset ℕ} {ψ : ℕ → Test U} {d : ℕ → ℝ} {D : ℝ}
    (hc : ∀ i ∈ s, Cost P Z (fun x => cis (h x (ψ i))) (d i))
    (hb : (∑ i ∈ s, d i) ≤ D) :
    Cost P Z (fun x => cis (h x (∑ i ∈ s, ψ i))) D := by
  have hex : ∀ i, ∃ g : X → ℂ, Measurable g ∧ (∀ x, ‖g x‖ ≤ 1) ∧
      (i ∈ s → (∫ x, ‖cis (h x (ψ i)) - g (Z x)‖ ∂P) ≤ d i) := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨g, hg, hu, he⟩ := hc i hi
      exact ⟨g, hg, hu, fun _ => he⟩
    · exact ⟨fun _ => 0, measurable_const, fun _ => by simp, fun h => absurd h hi⟩
  choose g hg hu he using hex
  have hcis : Measurable cis := by unfold cis; fun_prop
  have hnorm : ∀ y : ℝ, ‖cis y‖ = 1 := fun y => by
    unfold cis
    exact Complex.norm_exp_ofReal_mul_I y
  have hp := product_cost (P := P) (Z := Z) hz (s := s) (Y := fun i x => cis (h x (ψ i)))
    (g := g) (d := d)
    (fun i _ => hcis.comp_aemeasurable
      ((LQGMetric.measurable_distOn_apply (ψ i)).comp_aemeasurable hh))
    (fun i _ => ae_of_all _ fun x => (hnorm _).le) (fun i _ => hg i) (fun i _ => hu i)
    (fun i hi => he i hi)
  refine ⟨fun y => ∏ i ∈ s, g i y, hp.1, hp.2.1, le_trans (le_of_eq ?_) (hp.2.2.trans hb)⟩
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have e : cis (h x (∑ i ∈ s, ψ i)) = ∏ i ∈ s, cis (h x (ψ i)) := by
    rw [map_sum]
    unfold cis
    push_cast
    rw [Finset.sum_mul, Complex.exp_sum]
  dsimp only
  rw [e]

end IGBlueprint.Lib.N26_3
