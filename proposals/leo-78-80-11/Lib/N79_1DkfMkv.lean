import IGBlueprint.Lib.N79_1DkfGrw
import IGBlueprint.Lib.N79_1CloFin
import IGBlueprint.Lib.N79_1CovHlf
import IGBlueprint.Lib.N79_1CmnFin
import IGBlueprint.Lib.N80_5FinJnExc8

/-!
# Node 79.1: the Markov property at the grown cut

`cutLocal`, `cutMeasurable`, `cutAdmissible`: the pieces of `GaMarkov79`, proved. `markov` has one open input, `DiscMarkov` (Gaussian field theory without lines;
proved by the other group, not in our tree): given the field outside a finite union of discs, a pairing inside is the conditional mean plus an independent
zero boundary field of the discs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Dkf

open IGBlueprint IGBlueprint.AnnularCut LQGMetric QuantumZipper

/-- **The grown cut is read off the field outside the discs.** -/
theorem cutLocal (p : PairParameters) (hp : p.good) : QMarkov.CutLocal p := N79_1Clo.cutLocal_of_parts nested drivenLines N79_1Cov.coverHalf p hp

theorem cutAdmissible (p : PairParameters) : QMarkov.CutAdmissible p := fun J hJ => ⟨QLines.cut_window_admissible hJ,
  ContinuousOn.locallyIntegrableOn (fun z hz => (QLines.physicalMean_harmonic p hJ z hz).1.continuousAt.continuousWithinAt) J.window.isOpen.measurableSet⟩

/-- **The grown cut may be conditioned on.** -/
theorem cutMeasurable (p : PairParameters) : QMarkov.CutMeasurable p := by
  intro I s F hF
  obtain ⟨hI, -, -, hFm, hg⟩ := hF
  have : IsProbabilityMeasure (I.gaussian p) := QLines.gaussian_prob p I hI
  have hstd : StandardBorelSpace (Fld I.window) := LQGMetric.standardBorelSpace_distOn _
  have hmk : ∀ᵐ J ∂(I.gaussian p).map F, J.marked := QMeas.cut_ae_of_law hFm (hg.mono fun h ⟨_, _, hJ⟩ => hJ.2.1)
  refine ⟨fun C hC => ?_, fun f => ?_⟩
  · refine (Root80_5.CW.measurableSet_windowEvent hC).nullMeasurableSet.congr ?_
    filter_upwards [hmk] with J hJ
    exact propext (Root80_5.CW.mem_windowEvent hJ hC)
  · have hP : IsProbabilityMeasure ((I.gaussian p).map F) := ⟨by rw [Measure.map_apply_of_aemeasurable hFm .univ, preimage_univ, measure_univ]⟩
    obtain ⟨C, Z, Ψ, hC, hZ, hΨ, hKZ, hK⟩ := Root80_5.cutMeasurable_of p (fun μ _ h => N79_1Lwc.exists_mean_borel p μ h) Root80_5.markedNull 0 ⊤ f AnnularCut
      ((I.gaussian p).map F) id measurable_id hmk
    refine ⟨Ψ, hΨ, ?_⟩
    have hW : NullMeasurableSet {J : AnnularCut | tsupport (f : ℂ → ℝ) ⊆ points J.window} ((I.gaussian p).map F) := by
      refine (Root80_5.CW.measurableSet_windowEvent f.hasCompactSupport).nullMeasurableSet.congr ?_
      filter_upwards [hmk] with J hJ
      exact propext (Root80_5.CW.mem_windowEvent hJ f.hasCompactSupport)
    rw [Filter.EventuallyEq, ae_restrict_iff'₀ hW]
    filter_upwards [hmk, hKZ] with J hJ hJZ hf
    rw [(hK J hJ hJZ).2 hf]
    have hadm := cutAdmissible p J hJ
    have he := QMarkov.asTest_coe' f hf
    show ∫ k, cis (k (asTest J.window f)) ∂gffLaw J.window (J.physicalMean p) = _
    rw [N79_1Disc.integral_cis_gffLaw hadm.1 hadm.2]
    have h2 : zeroGFFTestCov J.window (asTest J.window f) (asTest J.window f) = greenCov (points J.window) f f := by
      show greenCov (points J.window) (asTest J.window f) (asTest J.window f) = _
      rw [he]
    unfold Root80_5.levelChar Root80_5.levelMean Root80_5.levelCov charGaussian
    rw [h2, he]
    simp only [zero_mul, add_zero]
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    ring

/-- **The Markov property at the grown cut**, from `DiscMarkov`. -/
theorem markov (p : PairParameters) (hp : p.good) (hdm : QMarkov.DiscMarkov p) : QRoot.Markov p :=
  QMarkov.markov_of_admissible (cutAdmissible p) (cutMeasurable p) (cutLocal p hp) hdm (N79_1.cutMean_of linesNested refFollows p hp (cutLocal p hp) hdm)

end IGBlueprint.Lib.N79_1Dkf
