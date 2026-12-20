import IGBlueprint.Lib.N4_1AmbientRealClock
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-! Deterministic-time observations of the continuous capacity clocks
and slopes supply the joint Borel reads needed by the actual integral
transport. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE.Ito.GenCont
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ}

theorem ambient_clock_joint_measurable {s : ℝ≥0 → Ω → ℝ≥0}
    (hs : ∀ t, Measurable (s t)) (hsc : ∀ ω, Continuous (s · ω)) :
    Measurable (fun p : Ω × ℝ => ambientRealClock (s · p.1) p.2) := by
  have hm : Measurable (fun p : ℝ≥0 × Ω => s p.1 p.2) :=
    measurable_uncurry_of_continuous_of_measurable hsc hs
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_snd
    (NNReal.continuous_coe.measurable.comp (hm.comp ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst)))

theorem ambient_inverse_joint_measurable {a : ℝ≥0 → Ω → ℝ≥0}
    (hS : ∀ t, IsStoppingTime F (fun ω => (a t ω:WithTop ℝ≥0)))
    (hac : ∀ ω, Continuous (a · ω)) :
    Measurable (fun p : Ω × ℝ => ambientRealClock (a · p.1) p.2) := by
  apply ambient_clock_joint_measurable _ hac
  intro t
  have h := (hS t).measurable'.untopA
  convert h using 1
  funext ω
  rfl

theorem ambient_clock_clamp_measurable {s : ℝ≥0 → Ω → ℝ≥0} {σ : Ω → ℝ≥0}
    (hs : ∀ t, Measurable (s t)) (hsc : ∀ ω, Continuous (s · ω)) (hσ : Measurable σ) (t : ℝ≥0) :
    Measurable fun ω => ambientRealClock (s · ω) (min (t:ℝ) (σ ω:ℝ)) :=
  (ambient_clock_joint_measurable hs hsc).comp (measurable_id.prodMk (measurable_const.min (NNReal.continuous_coe.measurable.comp hσ)))

theorem ambient_slope_joint_measurable {d : ℝ≥0 → Ω → ℝ}
    (hd : ∀ t, Measurable (d t)) (hdc : ∀ ω, Continuous (d · ω)) :
    Measurable (fun p : Ω × ℝ => d p.2.toNNReal p.1) :=
  (measurable_uncurry_of_continuous_of_measurable hdc hd).comp
    ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst)

end IGBlueprint.Lib.N4_1
