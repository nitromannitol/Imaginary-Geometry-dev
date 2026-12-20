import IGBlueprint.Lib.N22_1ExitMeas
import IGBlueprint.Lib.N22_1Posterior
import IGBlueprint.Lib.N22_1Clip

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N24_5 N29_2Seq

theorem good_of_planeCont {e : PlaneRay} (h : e∈planeCont) : e∈Good :=
  ⟨h.1.1,h.1.2,h.2⟩

def continuousGood (e : PlaneRay) : Good := ⟨planeContinuous e,good_of_planeCont (planeContinuous_cont e)⟩

theorem measurable_continuousGood : Measurable continuousGood :=
  measurable_planeContinuous.subtype_mk

theorem measurable_exitTime_version (V : Window) : Measurable (fun e : PlaneRay=>(planeContinuous e).exitTime V) :=
  (measurable_exitTime V).comp measurable_continuousGood

theorem measurable_exitRay_version (V : Window) : Measurable (fun e : PlaneRay=>(planeContinuous e).exitRay V) :=
  (measurable_exitRay V).comp measurable_continuousGood

theorem aemeasurable_exitTime {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {R : Ω→PlaneRay}
    (hR : Measurable R) (hc : ∀ᵐ x∂P,R x∈planeCont) (V : Window) :
    AEMeasurable (fun x=>(R x).exitTime V) P := by
  refine ((measurable_exitTime_version V).comp hR).aemeasurable.congr ?_
  filter_upwards [hc] with x hx
  simp [planeContinuous,hx]

theorem aemeasurable_exitRay {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {R : Ω→PlaneRay}
    (hR : Measurable R) (hc : ∀ᵐ x∂P,R x∈planeCont) (V : Window) :
    AEMeasurable (fun x=>(R x).exitRay V) P := by
  refine ((measurable_exitRay_version V).comp hR).aemeasurable.congr ?_
  filter_upwards [hc] with x hx
  simp [planeContinuous,hx]

theorem aemeasurable_exitRestrict {p : Seed} {U V O : Window} {m : ℂ→ℝ} {J : Measure (ExitPair U)}
    (hJ : ExitPrescription p m O J) : AEMeasurable (exitRestrict V) J :=
  (aemeasurable_exitRay measurable_fst (exit_continuous hJ) V).prodMk measurable_snd.aemeasurable

/-- For nested windows, clipping the larger stopped ray at the smaller
first exit retains admissibility and the passive mark condition. -/
theorem exit_geometry_restrict {p : Seed} {U V O : Window} {m : ℂ→ℝ} {J : Measure (ExitPair U)}
    (hJ : ExitPrescription p m O J) (hV : 0∈points V) (hVO : points V⊆points O) :
    ∀ᵐ x∂J, (x.1.exitRay V).stoppedAt V ∧ (x.1.exitRay V).admissibleTo ((x.1.exitRay V).exitTime V) ∧
      (p.ρ=0 → (x.1.exitRay V).passiveTo ((x.1.exitRay V).exitTime V)) := by
  filter_upwards [hJ.2.1,exit_continuous hJ] with x hx hc
  obtain ⟨ht,hT,hstop⟩ := stoppedAt_restrict hV hVO hx.1 hc.1.2 hx.2.1.1.1
  refine ⟨hstop,?_ ,?_⟩
  · rw [hT]
    exact admissibleTo_absolute hx.2.1 ht
  · intro hr
    rw [hT]
    exact passiveTo_absolute (hx.2.2 hr) ht

end IGBlueprint.Lib.N22_1
