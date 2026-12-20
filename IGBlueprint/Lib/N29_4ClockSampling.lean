import IGBlueprint.Lib.N29_4ClockChange
import InteractingSLE.Spec.Ito.GenCvTimeChange
import InteractingSLE.Stochastic.Martingale.OptionalSampling

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N29_4
open InteractingSLE InteractingSLE.Ito
open InteractingSLE.Ito.GenCont InteractingSLE.Sec6.Prop65
open MathFin.LevyQuadraticSums

/-- True martingales sampled at a bounded monotone family of finite
stopping times are martingales of the sampled filtration. -/
theorem martingale_readAt_bounded {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M F P) (hc : ∀ x, Continuous (M · x))
    {τ : ℝ≥0 → Ω → ℝ≥0} (hτ : ∀ t, IsStoppingTime F (fun x => (τ t x : WithTop ℝ≥0)))
    (hm : ∀ x, Monotone (τ · x)) {T : ℝ≥0} (hb : ∀ t x, τ t x ≤ T) :
    Martingale (readAt M τ) (samplingFiltration hτ hm) P := by
  have hrc : ∀ x t, ContinuousWithinAt (M · x) (Ici t) t := fun x t => (hc x).continuousAt.continuousWithinAt
  refine ⟨stronglyAdapted_readAt hM.1 hc hτ hm,fun s t hst => ?_⟩
  have h := Martingale.stoppedValue_ae_eq_condExp_of_rightContinuous hM hrc (hτ s) (hτ t)
    (fun x => WithTop.coe_le_coe.2 (hm x hst)) (T := T) (fun x => WithTop.coe_le_coe.2 (hb t x))
  exact h.symm

/-- A bounded stopped bracket clock supplies a sampled martingale and
its square compensated by the stopped identity clock. -/
theorem bounded_bracket_sampling {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M F P) (hM2 : Martingale (fun t x => M t x^2-A t x) F P)
    (hMc : ∀ x, Continuous (M · x)) {T : ℝ≥0}
    (hA : ∀ x, IsClockAt A (fun _ => T) x) :
    ∃ (τ : ℝ≥0 → Ω → ℝ≥0) (hτ : ∀ t, IsStoppingTime F (fun x => (τ t x : WithTop ℝ≥0)))
      (hm : ∀ x, Monotone (τ · x)),
      (∀ t x, τ t x ≤ T) ∧ (∀ t x, A (τ t x) x = min (t : ℝ) (A T x)) ∧
      Martingale (readAt M τ) (samplingFiltration hτ hm) P ∧
      Martingale (fun t x => readAt M τ t x^2-min (t : ℝ) (A T x)) (samplingFiltration hτ hm) P := by
  let τ := fun (t : ℝ≥0) x => lvl A (fun _ => T) (fun _ => (t : ℝ)) x
  have hAa := stronglyAdapted_of_martingale_sq_sub hM hM2
  have hτ (t : ℝ≥0) : IsStoppingTime F (fun x => (τ t x : WithTop ℝ≥0)) :=
    isStoppingTime_lvl hA (isStoppingTime_const F T)
      (fun u => measurableSet_le measurable_const (hAa u).measurable)
  have hm (x : Ω) : Monotone (τ · x) := fun s t hst => IsClockAt.lvl_mono (by exact_mod_cast hst)
  have hb (t : ℝ≥0) (x : Ω) : τ t x ≤ T := IsClockAt.lvl_le _
  have hclock (t : ℝ≥0) (x : Ω) : A (τ t x) x = min (t : ℝ) (A T x) := (hA x).clock_lvl t.2
  refine ⟨τ,hτ,hm,hb,hclock,martingale_readAt_bounded hM hMc hτ hm hb,?_⟩
  convert martingale_readAt_bounded hM2 (fun x => ((hMc x).pow 2).sub (hA x).cont) hτ hm hb using 1
  funext t x
  simp [readAt,hclock]

end IGBlueprint.Lib.N29_4
