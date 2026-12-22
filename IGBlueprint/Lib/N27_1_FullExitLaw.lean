import IGBlueprint.Lib.N27_1_LocalGiven
import IGBlueprint.Lib.N27_1_LabelCI
import IGBlueprint.Lib.N27_1_LabelReader
import IGBlueprint.Lib.N25_1Root
import IGBlueprint.Lib.N25_1Locality
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.RMkGiven

/-! 27.1: one kernel for the shifted local exit given the local and the full field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_1

theorem FullExitLaw {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : Background}
    {k θ : ℝ} {z : ℕ → ℂ} {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray}
    (hf : OrdinaryFamily b k P z (fun _ => θ) h γ)
    {K : Kernel (Fld b.U) (ℕ → Ray)} [IsMarkovKernel K] (hK : Given P h γ K)
    {W : Window} (hw : W ≤ b.U) (i : ℕ) (hz : z i ∈ points W) :
    let E := fun x => localExit b.U W (z i)
      (Ray.addIndex (γ x i) (pinShift b (Seed.flow k 0 0).r W (h x)))
    let L := fun T : Fld b.U => b.gauge.localize W T
    ∃ M : Kernel (Fld W) Ray, IsMarkovKernel M ∧
      Given P (L ∘ h) E M ∧ Given P h E (fun T => M (L T)) := by

  intro E L
  have : IsProbabilityMeasure P := hf.2.2.1
  obtain ⟨hL, hQ, hCI⟩ := LabelCI hf hw i hz
  obtain ⟨J, hJm, hJ, -⟩ := LabelReader hf hK hw i
  obtain ⟨M, hM, hM1, hM2⟩ := LocalGiven hL hQ hJ hCI
  have hF : h =ᵐ[P] hf.2.2.2.1.1.mk h := hf.2.2.2.1.1.ae_eq_mk
  have hE : (fun x => localExitRead b.U W (z i)
      (pinShift b (Seed.flow k 0 0).r W (hf.2.2.2.1.1.mk h x)) (γ x i)) =ᵐ[P] E := by
    filter_upwards [hF, (LabelRegular hf i).1] with x h1 h2
    show localExitRead b.U W (z i)
      (pinShift b (Seed.flow k 0 0).r W (hf.2.2.2.1.1.mk h x)) (γ x i) =
      localExit b.U W (z i) (Ray.addIndex (γ x i) (pinShift b (Seed.flow k 0 0).r W (h x)))
    rw [localExitRead_eq _ _ _ _ (fun m => (h2 m).1), ← h1]
  exact ⟨M, hM, RMk.given_congr hM1 (hF.symm.fun_comp L) hE, RMk.given_congr hM2 hF.symm hE⟩

end IGBlueprint.Lib.N27_1
