import IGBlueprint.Lib.N20_0Noise
import InteractingSLE.Spec.ZhanGT4.A1RefCDGlue

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib QuantumZipper.RS RadTransfer InteractingSLE

/-- A filtered Brownian motion in continuous-path form is independent
of each measurable initial record. -/
theorem filtered_future_independent {Ω A : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0→Ω→ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ x,Continuous (B · x)) {X : Ω→A} (hX : Measurable[F 0] X) :
    let H := toCPath B hBc
    Measurable H ∧ IndepFun X H P :=
  by
    intro H
    have hBm (t : ℝ≥0) : Measurable (B t) := (hB.2.1 t).mono (F.le _) le_rfl
    have hH : Measurable H := measurable_toCPath hBm hBc
    refine ⟨hH,?_⟩
    have hind := InteractingSLE.ZhanGT4.A1RefCD.indep_initial_path hB hX.comap_le
    let m := observed (fun x t=>B t x)
    have hHm : Measurable[m] H := by
      letI : MeasurableSpace Ω := m
      have ha : Measurable (fun x t=>B t x) := Measurable.of_comap_le le_rfl
      exact measurable_toCPath (fun t=>(measurable_pi_apply t).comp ha) hBc
    exact (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_right hind hHm.comap_le)

end IGBlueprint.Lib.N22_1
