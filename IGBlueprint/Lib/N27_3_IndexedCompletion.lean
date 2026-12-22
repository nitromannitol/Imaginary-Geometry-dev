import IGBlueprint.Lib.N27_3JointDefs
import IGBlueprint.Lib.N27_3_JointCompletion
import IGBlueprint.Lib.N27_4GateReady
import IGBlueprint.Lib.N42_1WordField

/-! Completion of the jointly conditioned sample of a panel by a sample of its reference field whose
two gate lines are regular, node 27.3. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper

theorem indexedCompletion {Ω : Type} [MeasurableSpace Ω] {k : ℝ} {U : Window} {P : Measure Ω}
    [IsProbabilityMeasure P] {R : Ω → Store U} {Y : Ω → Fld U} (hr : Measurable R)
    (hy : AEMeasurable Y P) (hk : flowing k) {E : GatePair → GateChart → Set HField}
    (he : ChartTypical k E) (w : Panel U) :
    ∀ᵐ x ∂P, w.g.valid k →
      (condDistrib Y R P (R x)).map (fun y => w.J (R x,y)) ≪
        w.g.steps.law.map (restrictField w.W) →
      (∀ᵐ h ∂w.g.steps.law, (R x,h) ∈ w.S) →
      ∃ h ∈ E w.g (w.C (R x)), (R x,h) ∈ w.S ∧
        restrictField w.W h = w.J (R x,Y x) ∧
        RegularLine w.g.x (w.g.steps.line k w.g.x w.g.α h) ∧
        RegularLine w.g.y (w.g.steps.line k w.g.y w.g.β h) := by
  by_cases hv : w.g.valid k
  swap
  · exact Eventually.of_forall fun x h => absurd h hv
  obtain ⟨A, hAm, hAfull, hAE⟩ := he w.g hv w.C w.W w.cap w.mapM w.argM w.turnM
  have hb := hv.1
  have hm := N42_1WordField.steps_mean_spec hb
  have hmi : LocallyIntegrableOn w.g.steps.mean (points hWin) :=
    ContinuousOn.locallyIntegrableOn
      (fun z hz => (hm.1 z hz).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet
  have : IsProbabilityMeasure w.g.steps.law :=
    N25_2.isProbabilityMeasure_gffLaw
      (LQGMetric.zbAdmissible_of_subset_H (U := hWin) subset_rfl) hmi
  have hreg : ∀ᵐ h ∂w.g.steps.law,
      h ∈ {h | RegularLine w.g.x (w.g.steps.line k w.g.x w.g.α h) ∧
        RegularLine w.g.y (w.g.steps.line k w.g.y w.g.β h)} :=
    (N27_4.ae_steps_line_simple hk hb hv.2.2.1).and
      (N27_4.ae_steps_line_simple hk hb hv.2.2.2)
  filter_upwards [joint_completion (ν := w.g.steps.law) (L := restrictField w.W) (J := w.J)
    hr.aemeasurable hy (N25_2.measurable_restrictField w.into) w.readM hreg
    (hAm.inter w.testM)] with x hx _ hac hS
  obtain ⟨h, hT, hL, hA, hS'⟩ := hx hac ((hAfull (R x)).and hS)
  exact ⟨h, hAE _ _ hA, hS', hL, hT.1, hT.2⟩

end IGBlueprint.Lib.N27_3
