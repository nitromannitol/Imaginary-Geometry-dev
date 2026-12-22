import IGBlueprint.S40Dictionary
import IGBlueprint.S05
import IGBlueprint.S04Local
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N1_2Restart

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N40_1

/-! The first cursor: a translation, attached to the constant past. -/

theorem HeadChart (k x : ℝ) (b : Steps) (h : HField) :
    let d := SwitchState.start k b x h
    ContinuousOn d.chart (closure half) ∧ MapsTo d.chart half half ∧
      d.past.finish = d.chart (pt 0) := by
  intro d
  have hc : d.chart = translate (x:ℂ) := rfl
  have hp : d.past = Curve.const (realPt x) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hc]
    exact (N30_2Trace.continuous_translate _).continuousOn
  · rw [hc]
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨z + x, ?_, rfl⟩
    show 0 < (z + (x:ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]
    exact hz
  · have he : Curve.const (realPt x) = Curve.ofRaw (ContinuousMap.const _ (realPt x)) :=
      N1_2.ofFun_eq_ofRaw (fun _ => rfl)
    rw [hp, hc, he, N4_3Rep.finish_ofRaw]
    show pt (x:ℂ) = pt (0 + (x:ℂ))
    rw [zero_add]

end IGBlueprint.Lib.N40_1
