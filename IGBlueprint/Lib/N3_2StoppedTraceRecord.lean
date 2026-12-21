import IGBlueprint.Lib.N3_2FiniteTargetTerminal
import InteractingSLE.Spec.ZhanGT4.A1G3L2StopGen
import InteractingSLE.Spec.Supplement.LPTrace

set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4

/-- The canonical stopped trace reconstructed from the actual
stopped driver and its own stopping time. -/
def stoppedPhysicalTrace {Ω : Type} (w : ℝ≥0→Ω→ℝ) (S : Ω→ℝ≥0) (ω : Ω) : ℝ≥0→ℂ :=
  (LP.drivingTrace ((S ω:ℝ≥0∞),fun t=>w (min t (S ω)) ω)).2

/-- The entire stopped source trace is a measurable path record in
the actual stopped sigma algebra. -/
theorem measurable_stoppedPhysicalTrace {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {w : ℝ≥0→Ω→ℝ} (hw : IsStronglyProgressive 𝓕 w)
    {S : Ω→ℝ≥0} (hS : IsStoppingTime 𝓕 fun ω=>(S ω:WithTop ℝ≥0)) :
    Measurable[hS.measurableSpace] (stoppedPhysicalTrace w S) := by
  have hSm := A1G3L2.measurable_stop_self hS (fun _=>rfl)
  have hWm : Measurable[hS.measurableSpace] (fun ω t=>w (min t (S ω)) ω) :=
    measurable_pi_iff.2 (fun t=>A1G3L2.measurable_stopped_at' hw hS (fun _=>rfl) t)
  exact measurable_snd.comp (LP.measurable_drivingTrace.comp
    ((ENNReal.measurable_coe.comp hSm).prodMk hWm))

/-- Samplewise reconstruction is the literal physical trace stopped
at S, including its value at the stopping time. -/
theorem stoppedPhysicalTrace_eq {Ω : Type} {w : ℝ≥0→Ω→ℝ} {S : Ω→ℝ≥0}
    (ω : Ω) {ζ : ℝ≥0∞} {η : ℝ≥0→ℂ} (hη : IsGeneratingTrace (w · ω) ζ η)
    (hw : ContinuousOn (w · ω) {t | (t:ℝ≥0∞)<ζ}) (hw0 : w 0 ω=0)
    (hS : (S ω:ℝ≥0∞)≤ζ) :
    stoppedPhysicalTrace w S ω=(fun t=>η (min t (S ω))) := by
  have hgen := hη.mono_horizon hS
  have hcont := hw.mono fun t ht=>ht.trans_le hS
  have he := LP.drivingTrace_eq hgen hcont hw0
    (w':=fun t=>w (min t (S ω)) ω) (fun t ht=>by
      rw [min_eq_left (ENNReal.coe_lt_coe.1 ht).le])
  have hs := congrArg Prod.snd he
  simpa [stoppedPhysicalTrace,←ENNReal.coe_min] using hs

/-- The stopped physical trace can thus be used directly as a
continuous-map record when it is almost surely (or, here, everywhere)
a genuine stopped generating trace. -/
theorem measurable_stoppedPhysicalTrace_continuousMap {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {w : ℝ≥0→Ω→ℝ} (hw : IsStronglyProgressive 𝓕 w)
    {S : Ω→ℝ≥0} (hS : IsStoppingTime 𝓕 fun ω=>(S ω:WithTop ℝ≥0))
    (hc : ∀ ω,Continuous (stoppedPhysicalTrace w S ω)) :
    Measurable[hS.measurableSpace] (fun ω=>(⟨stoppedPhysicalTrace w S ω,hc ω⟩ : C(ℝ≥0,ℂ))) := by
  exact ContinuousMap.measurable_iff_eval.2
    (fun t=>measurable_pi_iff.1 (measurable_stoppedPhysicalTrace hw hS) t)

end IGBlueprint.Lib.N3_2
