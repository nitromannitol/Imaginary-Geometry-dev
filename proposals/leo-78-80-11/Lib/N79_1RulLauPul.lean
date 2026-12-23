import IGBlueprint.Lib.N9_5FinField
import IGBlueprint.Lib.N21_1DiskCovTransport
import IGBlueprint.Lib.N34_4CompMeas
import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N79_1RulRaySte

/-!
# Step 1b of 79.1, `LaunchStep`: a mean off a window under a conformal chart

`split_pull`: if `M` is the mean of `h` off the window `A`, for some record, then the pulled field has the pulled mean off the pulled window, for the
same record. `pull_value`: the values of the pulled mean.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1Rul.Lau

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul.Ray
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)

variable {U V : Window} {f : ℂ → ℂ} {β : ℂ → ℝ}

/-- The part of `V` which is read in `W`. -/
def back (V : Window) (f : ℂ → ℂ) (W : Window) : Window := win (points V ∩ f ⁻¹' points W)

theorem points_back (hc : ContinuousOn f (points V)) (W : Window) : points (back V f W) = points V ∩ f ⁻¹' points W :=
  (hc.isOpen_inter_preimage V.isOpen W.isOpen).interior_eq

theorem back_le (V : Window) (f : ℂ → ℂ) (W : Window) : back V f W ≤ V := interior_subset.trans inter_subset_left

theorem back_conf (hc : IsConformalBijection f (points V) (points U)) {W : Window} (hW : W ≤ U) :
    IsConformalBijection f (points (back V f W)) (points W) := by
  rw [points_back hc.1.continuousOn]
  refine ⟨hc.1.mono inter_subset_left, fun z hz => hz.2, hc.2.injOn.mono inter_subset_left, fun y hy => ?_⟩
  obtain ⟨z, hz, rfl⟩ := hc.2.surjOn (hW hy)
  exact ⟨z, ⟨hz, hy⟩, rfl⟩

theorem back_meas (hc : ContinuousOn f (points V)) : Measurable (back V f) := by
  refine N34_4.measurable_window_of_subset _ fun O hO => N34_4.measurableSet_open_subset hO _ fun K hK => ?_
  by_cases h : K ⊆ points V
  · have e : {W : Window | K ⊆ points (back V f W)} = {W : Window | f '' K ⊆ points W} := by
      ext W
      simp only [mem_ofPred_eq, points_back hc, subset_inter_iff, h, true_and, image_subset_iff]
    rw [e]
    exact N2_3.measurableSet_subset_window (hK.image_of_continuousOn (hc.mono h))
  · have e : {W : Window | K ⊆ points (back V f W)} = ∅ := by
      ext W
      simp only [mem_ofPred_eq, points_back hc, subset_inter_iff, h, false_and, mem_empty_iff_false]
    rw [e]; exact MeasurableSet.empty

/-- **The values of a pulled harmonic field.** -/
theorem pull_value (hc : IsConformalBijection f (points V) (points U)) (hβ : Harmonic (points V) β) {W : Window} (hW : W ≤ U) {T : Fld U}
    (hT : HarmonicDist T (points W)) : HarmonicDist (pullAdd V f β T) (points (back V f W)) ∧
      ∀ z ∈ points (back V f W), hvalue (pullAdd V f β T) z = hvalue T (f z) + β z := by
  obtain ⟨g, h1, h2⟩ := hT
  have hp := points_back hc.1.continuousOn W
  have hO := (back V f W).isOpen
  have hbc : ContinuousOn β (points V) := fun w hw => (hβ w hw).1.continuousAt.continuousWithinAt
  have h3 : Harmonic (points (back V f W)) fun w => g (f w) + β w := fun w hw => by
    rw [hp] at hw
    exact (N4_1.harmonicAt_comp (h1 _ hw.2) (hc.1.analyticAt (V.isOpen.mem_nhds hw.1))).add (hβ w hw.1)
  have h4 : Represents (pullAdd V f β T) (points (back V f W)) fun w => g (f w) + β w := fun φ hφ => by
    obtain ⟨ψ, p1, p2⟩ := N21_2Fin.exists_push hc.1 hc.2.injOn hc.2.mapsTo φ
    have key : ∀ v : ℂ → ℝ, ContinuousOn v (points (back V f W)) → Integrable fun w => v w * φ w := fun v hv => by
      refine Continuous.integrable_of_hasCompactSupport (continuous_of_tsupport fun x hx => ?_) φ.hasCompactSupport.mul_left
      have hx' := hφ (tsupport_mul_subset_right hx)
      exact (hv.continuousAt (hO.mem_nhds hx')).mul φ.continuous.continuousAt
    have k1 : ContinuousOn (fun w => g (f w)) (points (back V f W)) := by
      rw [hp]
      exact ContinuousOn.comp (fun w hw => (h1 w hw).1.continuousAt.continuousWithinAt) (hc.1.continuousOn.mono inter_subset_left) fun w hw => hw.2
    rw [p1.apply hc.1 hc.2.injOn hc.2.mapsTo hbc, h2 _ (p2.trans (by
        rintro _ ⟨z, hz, rfl⟩
        have := hφ hz
        rw [hp] at this
        exact this.2)),
      p1.integral hc.1 hc.2.injOn hc.2.mapsTo, ← integral_add (key _ k1) (key β (hbc.mono (back_le V f W)))]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    show _ = (g (f w) + β w) * φ w
    ring
  refine ⟨⟨_, h3, h4⟩, fun w hw => ?_⟩
  rw [N26_2.hvalue_eq hO (back_le V f W) h3 h4 hw, N26_2.hvalue_eq W.isOpen hW h1 h2 (by rw [hp] at hw; exact hw.2)]

theorem known_map {Ω X Y : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω}
    {Z : Ω → X} {F : X → Y} (hF : Measurable F) (h : Recorded P G Z) : Recorded P G (F ∘ Z) :=
  ⟨hF.comp_aemeasurable h.1, fun _ hB => h.2 _ (hF hB)⟩

theorem green_pull {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {h M : Ω → Fld U} {A : Ω → Window}
    (hc : IsConformalBijection f V U) (hbc : ContinuousOn β (points V)) (hA : ∀ᵐ x ∂P, A x ≤ U)
    (H : GreenGiven P G (fun x => h x - M x) (fun _ => 0) (points ∘ A)) :
    GreenGiven P G (fun x => pullAdd V f β (h x) - pullAdd V f β (M x)) (fun _ => 0) (points ∘ fun x => back V f (A x)) := by
  refine ⟨aemeasurable_const, fun B _ => ?_, fun φ => ?_⟩
  · by_cases h0 : (0 : Fld V) ∈ B
    · exact ⟨univ, @MeasurableSet.univ _ G, Eventually.of_forall fun x => iff_of_true h0 (mem_univ _)⟩
    · exact ⟨∅, @MeasurableSet.empty _ G, Eventually.of_forall fun x => iff_of_false h0 (notMem_empty _)⟩
  · have e : (fun x => cis ((pullAdd V f β (h x) - pullAdd V f β (M x)) φ)) = fun x => cis ((h x - M x) (confPushTest hc φ)) := by
      funext x
      congr 1
      have a1 : pullAdd V f β (h x) φ = _ := N9_5Fin.pull_eq hc hbc (h x) φ
      have a2 : pullAdd V f β (M x) φ = _ := N9_5Fin.pull_eq hc hbc (M x) φ
      show pullAdd V f β (h x) φ - pullAdd V f β (M x) φ = h x (confPushTest hc φ) - M x (confPushTest hc φ)
      rw [a1, a2]; ring
    refine (Filter.EventuallyEq.of_eq (congrArg (condExp G P) e)).trans ((H.2.2 (confPushTest hc φ)).trans ?_)
    filter_upwards [hA] with x a1
    have a2 := N21_1Pair.covariance_conformal_subdomain (O := back V f (A x)) (Q := A x) hc (back_le V f (A x)) (back_conf hc a1) φ φ
    show charGaussian (0 : ℝ) (greenCov (points (A x)) (confPushTest hc φ) (confPushTest hc φ)) = charGaussian (0 : ℝ) (greenCov (points (back V f (A x))) φ φ)
    exact congrArg (charGaussian 0) a2

/-- **A mean off a window, in a chart.** -/
theorem split_pull {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {m m' : ℂ → ℝ} {h M : Ω → Fld U} {A : Ω → Window}
    (hc : IsConformalBijection f V U) (hβ : Harmonic (points V) β) (hA : ∀ᵐ x ∂P, A x ≤ U)
    (H : SplitMean (.proper U m) P G h A M) :
    SplitMean (.proper V m') P G (fun x => pullAdd V f β (h x)) (fun x => back V f (A x)) (fun x => pullAdd V f β (M x)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  have hbc : ContinuousOn β (points V) := fun w hw => (hβ w hw).1.continuousAt.continuousWithinAt
  have hm := N9_5Fin.meas_pull hc hbc
  have h3' : Recorded P G M := h3
  refine ⟨known_map (F := back V f) (back_meas hc.1.continuousOn) h1, hm.comp_aemeasurable h2, ?_, ?_, green_pull hc hbc hA h5⟩
  · exact known_map (F := fun T : Fld U => pullAdd V f β T) hm h3'
  · filter_upwards [hA, h4] with x a1 a2
    exact (pull_value hc hβ a1 a2).1

end IGBlueprint.Lib.N79_1Rul.Lau
