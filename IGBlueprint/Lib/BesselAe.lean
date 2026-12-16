import IGBlueprint.Lib.BesselDom

/-!
# Bessel zeros for a Brownian motion with almost surely continuous paths

The lemmas of `BesselRec` and `BesselDom` ask for continuity of every path. Here:

* `exists_cont_version`: a pre-Brownian motion with almost surely continuous, measurable
  coordinates agrees almost surely with one whose every path is continuous (set it to `0` on a
  measurable null set containing the discontinuous paths);
* `ae_zero_early_ae`: almost surely the Bessel path of drift `c ∈ (0, 1/2)` from `0` driven by `B`
  exists and vanishes at arbitrarily small positive times;
* `ae_zero_early_girsanov_ae`: the same for the driver `-(B + ∫ theta a)` of `BesselDom`, for a
  filtered Brownian motion `B` whose paths are continuous only almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InteractingSLE InteractingSLE.Bessel
  InteractingSLE.Girsanov
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.BesselAe

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **A version with every path continuous.** -/
theorem exists_cont_version (hB : IsPreBrownianReal B P) (hBc : ∀ᵐ ω ∂P, Continuous (B · ω))
    (hBm : ∀ t, Measurable (B t)) :
    ∃ B' : ℝ≥0 → Ω → ℝ, IsPreBrownianReal B' P ∧ (∀ ω, Continuous (B' · ω)) ∧
      (∀ t, Measurable (B' t)) ∧ ∀ᵐ ω ∂P, ∀ t, B' t ω = B t ω := by
  classical
  set N := toMeasurable P {ω | ¬ Continuous (B · ω)} with hNdef
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : P N = 0 := by
    rw [hNdef, measure_toMeasurable]
    exact ae_iff.1 hBc
  have hsub : ∀ ω, ω ∉ N → Continuous (B · ω) := fun ω hω => by
    by_contra h
    exact hω (subset_toMeasurable _ _ h)
  have hae : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  refine ⟨fun t ω => if ω ∈ N then 0 else B t ω, ?_, fun ω => ?_, fun t => ?_, ?_⟩
  · refine hB.congr fun t => ?_
    filter_upwards [hae] with ω hω
    simp [hω]
  · by_cases h : ω ∈ N
    · simpa [h] using continuous_const
    · simpa [h] using hsub ω h
  · exact Measurable.ite hN measurable_const (hBm t)
  · filter_upwards [hae] with ω hω t
    simp [hω]

/-- **Zeros at small times, almost surely continuous paths.** -/
theorem ae_zero_early_ae (hB : IsPreBrownianReal B P) (hBc : ∀ᵐ ω ∂P, Continuous (B · ω))
    (hBm : ∀ t, Measurable (B t)) {c : ℝ} (hc : 0 < c) (hc2 : c < 1 / 2) :
    ∀ᵐ ω ∂P, ∃ X : ℝ≥0 → ℝ, IsBesselPath c 0 (fun t => B t ω) X ∧
      ∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧ X t = 0 := by
  obtain ⟨B', hB', hB'c, hB'm, heq⟩ := exists_cont_version hB hBc hBm
  filter_upwards [ae_isBesselPath hB' hB'c hB'm hc le_rfl,
    BesselRec.ae_zero_early_final hB' hB'c hB'm hc hc2, heq] with ω h1 h2 h3
  have hdrv : (fun t => B' t ω) = fun t => B t ω := funext h3
  refine ⟨fun t => besselProc c 0 B' t ω, ?_, h2⟩
  rw [← hdrv]
  exact h1

/-- **Zeros at small times after the change of drift**, for a filtered Brownian motion whose
paths are continuous only almost surely. -/
theorem ae_zero_early_girsanov_ae {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} [IsProbabilityMeasure P]
    (hBF : IsFilteredBrownianReal 𝓕 B P) (hBm : ∀ r, Measurable (B r)) (a : ℝ) {c : ℝ}
    (hc : 0 < c) (hc2 : c < 1 / 2) :
    ∀ᵐ ω ∂P, ∃ X : ℝ≥0 → ℝ, IsBesselPath c 0 (fun t => -girsanovProcess B (BesselDom.theta a) t ω) X ∧
      ∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧ X t = 0 := by
  haveI := isFilteredPreBrownian_of_isFilteredBrownianReal hBF
  have hθ := BesselDom.isStronglyProgressive_theta (Ω := Ω) (𝓕 := 𝓕) a
  have hθb : ∀ t ω, |BesselDom.theta (Ω := Ω) a t ω| ≤ |a| := fun t _ => BesselDom.abs_prof_le a t
  have hθreg := BesselDom.isRiemannRegular_theta (Ω := Ω) (P := P) a
  have hθT : ∀ t ω, (1 : ℝ≥0) ≤ t → BesselDom.theta (Ω := Ω) a t ω = 0 := fun t _ ht =>
    BesselDom.prof_of_le a ht
  have hQ := isFilteredBrownianReal_girsanov hBF hθ hθb hθreg hθT
  have hE := isEquivProbMeasure_girsanovMeasure (B := B) (P := P) (𝓕 := 𝓕) hθ.stronglyAdapted hθb
    hθreg 1
  haveI := hE.isProb
  have hBQ := hQ.1.neg
  have hBm' : ∀ r, Measurable ((-girsanovProcess B (BesselDom.theta (Ω := Ω) a)) r) := fun r => by
    have : (-girsanovProcess B (BesselDom.theta (Ω := Ω) a)) r =
        fun ω => -(B r ω + ∫ u in (0 : ℝ)..(r : ℝ), BesselDom.prof a u.toNNReal) := by
      funext ω
      rfl
    rw [this]
    exact ((hBm r).add measurable_const).neg
  have h := ae_zero_early_ae hBQ.toIsPreBrownianReal hBQ.cont hBm' hc hc2
  exact hE.ac'.ae_le h

end IGBlueprint.Lib.BesselAe
