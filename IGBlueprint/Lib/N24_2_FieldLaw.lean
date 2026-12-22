import IGBlueprint.Lib.N21_1PairCopies
import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.N21_1PairCodeFiltration
import IGBlueprint.Lib.N21_1PairCodePast
import IGBlueprint.Lib.N21_1PairMarkovGiven
import IGBlueprint.Lib.N21_1DiskRestartFieldFiber
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.N24_2_RestLaw
import IGBlueprint.Lib.N21_2GivenChar
import IGBlueprint.Lib.N21_2AeDescendPred
import IGBlueprint.Lib.N25_5BankDenseMoment
import IGBlueprint.Lib.N27_1DiskCongr
import IGBlueprint.Lib.N77_5Cond
import IGBlueprint.Lib.RMkGiven
import IGBlueprint.Lib.N24_2_CommonPhase
import IGBlueprint.Lib.N24_2_FreshKernel
import IGBlueprint.Lib.N24_2_FreshPhase

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

theorem field_law {q b C : ℝ} {a : CircleWord} (hq : 0 < q) (ha : a.legal)
    {J : Measure DiskPair} (hJ : DiskSurvival q b C a J) (s : ℝ≥0)
    [IsProbabilityMeasure (J.map pack)] :
    ∀ᵐ c ∂(J.map pack).map (hist s),
      (restarted (J.map pack) a q b s c).map Prod.snd =
        gffLaw dWin (((decodeRadial c).atCut a s).harmonic q C) := by
  obtain ⟨L, hL⟩ := (n21_1 q b C hq).2
  have hK := N24_1.diskSurvival_of_diskKernels hq hL ha
  haveI : IsProbabilityMeasure (L a) := hK.1
  obtain ⟨hpack, -, -, -, -⟩ := run_data hq ha hK
  haveI : IsProbabilityMeasure ((L a).map pack) :=
    (Measure.isProbabilityMeasure_map_iff hpack.aemeasurable).2 inferInstance
  obtain ⟨hh, hag⟩ := common_phase hq ha hJ s hK
  have hcan := canonical_restart hq ha hL s
  rw [← hh] at hcan
  have hleg := rest_law hq ha hJ s
  filter_upwards [hag, hcan, hleg] with c h1 h2 h3
  have hc : Continuous (decodeRadial c).W := (decodeRadial_continuous c).1
  have hF := measurable_diskRechart_field hc a q b s
  have hm : ∀ (Q : Measure Run) [IsProbabilityMeasure Q], (restarted Q a q b s c).map Prod.snd
      = (fieldAt Q s c).map ((decodeRadial c).rechart (a.strength q) (chi q) b s) := by
    intro Q _
    unfold restarted fieldAt
    rw [Measure.map_map measurable_snd (fresh_meas a q b s c), Measure.map_map hF measurable_snd]
    rfl
  have hprob : ∀ (Q : Measure Run) [IsProbabilityMeasure Q], IsProbabilityMeasure (fieldAt Q s c) :=
    fun Q _ => (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  haveI := hprob (J.map pack)
  haveI := hprob ((L a).map pack)
  rw [hm (J.map pack), fresh_phase_full hc a q b s h1, ← hm ((L a).map pack), h2]
  exact (hL.2 _ h3.1.1).1.2

end IGBlueprint.Lib.N24_2
