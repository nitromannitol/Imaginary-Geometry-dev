import IGBlueprint.Lib.N27_1_LabelRegular
import IGBlueprint.Lib.N25_1Root
import IGBlueprint.Lib.N25_1Locality
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.RMkGiven

/-! 27.1: the local exits of one label are conditionally independent of the full field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_1

theorem LabelCI {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {b : Background}
    {k θ : ℝ} {z : ℕ → ℂ} {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray}
    (hf : OrdinaryFamily b k P z (fun _ => θ) h γ)
    {W : Window} (hw : W ≤ b.U) (i : ℕ) (hz : z i ∈ points W) :
    let F := hf.2.2.2.1.1.mk h
    let L := fun T : Fld b.U => b.gauge.localize W T
    let E := fun x => localExitRead b.U W (z i) (pinShift b (Seed.flow k 0 0).r W (F x)) (γ x i)
    Measurable L ∧ Given P (L ∘ F) F (condDistrib F (L ∘ F) P) ∧
    CondIndepGivenKernel P E F L (condDistrib F (L ∘ F) P) := by

  intro F L E
  obtain ⟨h1, h2, h3⟩ := LabelRegular hf i
  have hp : (Seed.flow k 0 0).good := flow_good' hf.1
  have hfits := hf.2.1
  have hL : Measurable (fun T : Fld b.U => b.gauge.localize W T) :=
    N25_1.measurable_localize hfits.1
      (fun h => ⟨(Seed.flow k 0 0).r, N21_2.seed_r_pos hp, hfits.2.2 h⟩) hw ⟨z i, hz⟩
  have hFm : Measurable F := hf.2.2.2.1.1.measurable_mk
  refine ⟨hL, N21_2.given_condDistrib (hL.comp hFm).aemeasurable hFm.aemeasurable, ?_⟩
  exact condIndep_localExits_label n22_1_hyp hp hfits hf.2.2.2.1 (hf.2.2.2.2.1 i) hw hL h3 h1 h2

end IGBlueprint.Lib.N27_1
