import IGBlueprint.Lib.N78_TrlFin

/-!
# Node 78.1: the clause `GapZero` inside `Base`

Since 12-23 `GapZero` is the last clause of `Base` (`N78_1FinWrd`), so the former `BaseZ`, `SucceedsZ`, `trialMapZ`, `Source.trialZ` are `Base`, `Succeeds`,
`trialMap`, `Source.trial`, and `baseZ_measurable`, `trialZ_measurable`, `trialZ_factor` are `base_measurable`, `trial_measurable`, `trial_factor` of `N78_TrlFin`.
Here: the clause as a condition on the rays, its measurability, and the trial of a failure.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Gpz
open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_TrlFin

/-- On `Base` the terminal index of each auxiliary is the one which the experiment asks for. -/
theorem idx_of_base {q : ℝ} (hk : flowing q) {e : Exp} {x : DirectedPair} {γ : Ray × Ray} (hB : Base e x γ) (hR : ∀ j, rayOf γ j ∈ Reg q) :
    ∀ j, Idx (wanted e j) (rayOf γ j) := by
  obtain ⟨-, hc, hl, -, hz⟩ := (base_iff e x γ).1 hB
  exact (gapZero_iff' hk hc hl hR).1 hz

end IGBlueprint.Lib.N78_Gpz

namespace IGBlueprint.E3
open IGBlueprint.Lib.N78_TrlFin IGBlueprint.Lib.N78_Gpz

/-- **`GapZero` is measurable inside `Base`.** -/
theorem measurableSet_gapZero {p : PairParameters} {P : Measure DirectedPair} {e : Exp} {κ : Kernel DirectedPair (Ray × Ray)} (s : Setting p P e κ) :
    NullMeasurableSet {q : DirectedPair × (Ray × Ray) | Base e q.1 q.2 ∧ GapZero e q.1 q.2} (P ⊗ₘ κ) := by
  have h : {q : DirectedPair × (Ray × Ray) | Base e q.1 q.2 ∧ GapZero e q.1 q.2} = {q | Base e q.1 q.2} :=
    Set.ext fun q => ⟨fun h => h.1, fun h => ⟨h, h.2.2.2.2.2.2.2⟩⟩
  rw [h]
  exact baseMeas p P e κ s

attribute [local irreducible] aux auxTrial cut lineG obsG in
/-- The trial of a failure is a.e. measurable. -/
theorem badTrial_aem {p : PairParameters} {P : Measure DirectedPair} {e : Exp} {κ : Kernel DirectedPair (Ray × Ray)} (s : Setting p P e κ)
    (δ : Decor) (hδ : ∀ e, Measurable (δ e)) :
    AEMeasurable (fun q : DirectedPair × (Ray × Ray) => badTrial e δ q.1 q.2) (P ⊗ₘ κ) := by
  set ν := P ⊗ₘ κ with hν
  have hauxj : ∀ j, AEMeasurable (fun q : DirectedPair × (Ray × Ray) => aux e q.1 q.2 j) ν := fun j => auxMeas p P e κ s j
  have haux : AEMeasurable (fun q : DirectedPair × (Ray × Ray) => (aux e q.1 q.2 false, aux e q.1 q.2 true)) ν := (hauxj false).prodMk (hauxj true)
  have hobs : AEMeasurable (fun q : DirectedPair × (Ray × Ray) => obs e δ q.1 q.2) ν := by
    have key : ∀ A : DirectedPair × (Ray × Ray) → Bool → Curve, (∀ j, AEMeasurable (fun q => A q j) ν) →
        AEMeasurable (fun q => obsG e δ q.1 (A q)) ν := by
      intro A hA'
      have hA'' : AEMeasurable A ν := aemeasurable_pi_iff.2 hA'
      have hc : AEMeasurable (fun q => ((q.1, A q) : Pairs)) ν := measurable_fst.aemeasurable.prodMk hA''
      have h := (m_obs e δ hδ).comp_aemeasurable hc
      exact h
    simp only [obs_eq]
    exact key (fun q => aux e q.1 q.2) hauxj
  have hdata : AEMeasurable (fun q : DirectedPair × (Ray × Ray) => (⟨obs e δ q.1 q.2, default, 0, 0, 0, 0⟩ : AnnularCut)) ν := by
    have m : Measurable fun o : OuterObservation => (⟨o, default, 0, 0, 0, 0⟩ : AnnularCut) :=
      measurable_comap_iff.2 (measurable_id.prodMk (measurable_const (a := ((default : Curve), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)))))
    have h := m.comp_aemeasurable hobs
    exact h
  exact aem_trial hobs hdata haux (aemeasurable_const (b := (default : DirectedPair))) measurable_fst.aemeasurable
    (aemeasurable_const (b := (Classical.ofNonempty : PlaneField))) (aemeasurable_const (b := false))

end IGBlueprint.E3
