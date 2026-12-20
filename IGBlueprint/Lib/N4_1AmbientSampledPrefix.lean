import IGBlueprint.Lib.N4_1AmbientClockSigma

/-! At an original deterministic time the entire image prefix up to
its random capacity is observable in the original filtration. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory InteractingSLE.Ito.GenCont
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
variable {Ω : Type} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous]
    {s a : ℝ≥0 → Ω → ℝ≥0} {V : ℝ≥0 → Ω → ℝ}

theorem ambient_sampled_prefix_adapted
    (ha : ∀ u, IsStoppingTime F (fun ω => (a u ω:WithTop ℝ≥0)))
    (ham : ∀ ω, Monotone (a · ω)) (hs : ∀ ω, StrictMono (s · ω))
    (hInv : ∀ u ω, s (a u ω) ω=u)
    (hV : ∀ t, Measurable[samplingFiltration ha ham t] (V t))
    (hVc : ∀ ω, Continuous (V · ω)) (t u : ℝ≥0) :
    Measurable[F t] (fun ω => V (min u (s t ω)) ω) := by
  have hp : StronglyAdapted (samplingFiltration ha ham) V := fun t => (hV t).stronglyMeasurable
  have hprog := hp.isStronglyProgressive_of_continuous hVc
  have ht := isStoppingTime_const F t
  have hζ := ambient_clock_stop_image ha ham hs hInv ht
  have hm := measurable_stoppedValue hprog (hζ.min_const u)
  have hle := (hζ.min_const u).measurableSpace_mono hζ (fun ω => min_le_left _ _)
  have he := ambient_clock_stop_sigma ha ham hs hInv ht
  rw [IsStoppingTime.measurableSpace_const] at he
  have h := hm.mono (hle.trans_eq he) le_rfl
  convert h using 1
  funext ω
  change V (min u (s t ω)) ω=V (min (s t ω:WithTop ℝ≥0) (u:WithTop ℝ≥0)).untopA ω
  rw [←WithTop.coe_min,min_comm]
  rfl

end IGBlueprint.Lib.N4_1
