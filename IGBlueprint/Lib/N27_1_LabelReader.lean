import IGBlueprint.Lib.N27_1_ReadGiven
import IGBlueprint.Lib.N25_1Root
import IGBlueprint.Lib.N25_1Locality
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.RMkGiven

/-! 27.1: the local exit of one label has a Given kernel over the full field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_1

theorem LabelReader {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : Background}
    {k θ : ℝ} {z : ℕ → ℂ} {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray}
    (hf : OrdinaryFamily b k P z (fun _ => θ) h γ)
    {K : Kernel (Fld b.U) (ℕ → Ray)} [IsMarkovKernel K] (hK : Given P h γ K) {W : Window} (hw : W ≤ b.U) (i : ℕ) :
    let F := hf.2.2.2.1.1.mk h
    let L := fun T : Fld b.U => b.gauge.localize W T
    let E := fun x => localExitRead b.U W (z i) (pinShift b (Seed.flow k 0 0).r W (F x)) (γ x i)
    ∃ J : Kernel (Fld b.U) Ray, IsMarkovKernel J ∧ Given P F E J ∧
      ∀ T, J T = (K T).map (fun w => localExitRead b.U W (z i)
        (pinShift b (Seed.flow k 0 0).r W T) (w i)) := by

  intro F L E
  have : IsProbabilityMeasure P := hf.2.2.1
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  obtain ⟨ω⟩ := this
  have : Nonempty (ℕ → Ray) := ⟨γ ω⟩
  have hK' : Given P F γ K := RMk.given_congr hK hf.2.2.2.1.1.ae_eq_mk (EventuallyEq.refl _ _)
  have hm : Measurable (fun q : Fld b.U × (ℕ → Ray) => localExitRead b.U W (z i)
      (pinShift b (Seed.flow k 0 0).r W q.1) (q.2 i)) :=
    measurable_localExitRead b.U W (z i) ((measurable_pinShift b _ hw).comp measurable_fst)
      ((measurable_pi_apply i).comp measurable_snd)
  exact ReadGiven hK' hm

end IGBlueprint.Lib.N27_1
