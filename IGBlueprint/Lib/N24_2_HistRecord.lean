import IGBlueprint.Lib.N21_1PairCopies
import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.N21_1PairCodeFiltration
import IGBlueprint.Lib.N21_1PairCodePast
import IGBlueprint.Lib.N21_1PairMarkovGiven
import IGBlueprint.Lib.N21_1DiskRestartFieldFiber
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.N24_2_Run

/-! 24.2/16. The stopped code carries the history record. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

def recAt (a : CircleWord) (s : ℝ≥0) (c : RadialCode) := (decodeRadial c).record a s

theorem hist_record (a : CircleWord) (s : ℝ≥0) :
    Measurable (recAt a s) ∧
    (∀ x : Run, recAt a s (hist s x) = (unpack x).1.record a s) ∧
    ∃ F : RMk.Rec → RadialCode, Measurable F ∧
      ∀ x : Run, encodeRadial (decodeRadial x.1) = x.1 →
        F ((unpack x).1.record a s) = hist s x := by
  refine ⟨(measurable_record_eval a).comp (measurable_id.prodMk (measurable_const (a := s))),
    fun x => ?_, ?_⟩
  · have hpast : (decodeRadial (stopRadialCode s x.1)).past s = (decodeRadial x.1).past s := by
      rw [past_of_stopRadialCode (stopRadialCode s x.1) s, stopRadialCode_stop s s le_rfl,
        ← past_of_stopRadialCode x.1 s]
    have hW : (decodeRadial (stopRadialCode s x.1)).W s = (decodeRadial x.1).W s := by
      have h := congrFun (congrArg (fun p => p.1) hpast) s
      simpa only [Radial.past, min_self] using h
    have hV : ∀ i, (decodeRadial (stopRadialCode s x.1)).V i s = (decodeRadial x.1).V i s := by
      intro i
      have h := congrFun (congrFun (congrArg (fun p => p.2.1) hpast) i) s
      simpa only [Radial.past, min_self] using h
    have hcut : (decodeRadial (stopRadialCode s x.1)).atCut a s
        = (decodeRadial x.1).atCut a s := by
      unfold Radial.atCut
      simp only [hW, hV]
    exact Prod.ext rfl (Prod.ext hpast hcut)
  · refine ⟨fun z => (InteractingSLE.Sec2.Assembly.enc z.2.1.1,
      (fun i => InteractingSLE.Sec2.Assembly.enc (z.2.1.2.1 i), z.2.1.2.2)), ?_, fun x hx => ?_⟩
    · exact (OneStrong.measurable_enc.comp measurable_snd.fst.fst).prodMk
        ((Measurable.of_eval fun i => OneStrong.measurable_enc.comp
          ((measurable_pi_apply i).comp measurable_snd.fst.snd.fst)).prodMk
          measurable_snd.fst.snd.snd)
    · change encodePast (decodeRadial x.1) s = stopRadialCode s x.1
      rw [encodePast_eq_stopRadialCode (decodeRadial_continuous x.1) s, hx]

theorem fresh_meas (a : CircleWord) (q b : ℝ) (s : ℝ≥0) (c : RadialCode) :
    Measurable (fresh a q b s c) := by
  have h1 : Measurable (fun x : Run => (decodeRadial x.1).rest s) :=
    measurable_restRadial_eval.comp (measurable_fst.prodMk (measurable_const (a := s)))
  have h2 : Measurable (fun x : Run =>
      (decodeRadial c).rechart (a.strength q) (chi q) b s x.2) :=
    (measurable_diskRechart_field (continuous_decodeAngle c.1) a q b s).comp measurable_snd
  exact h1.prodMk h2

end IGBlueprint.Lib.N24_2
