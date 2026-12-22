import IGBlueprint.Lib.N21_1PairCopies
import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.N21_1PairCodeFiltration
import IGBlueprint.Lib.N21_1PairCodePast
import IGBlueprint.Lib.N21_1PairMarkovGiven
import IGBlueprint.Lib.N21_1DiskRestartFieldFiber
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.N24_2_RestLaw
import IGBlueprint.Lib.N21_2GivenChar
import IGBlueprint.Lib.N21_2AeDescendPred
import IGBlueprint.Lib.N25_5BankDenseMoment
import IGBlueprint.Lib.N27_1DiskCongr
import IGBlueprint.Lib.N77_5Cond
import IGBlueprint.Lib.RMkGiven
import IGBlueprint.Lib.N24_2_DensePhase

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical Distributions
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

private theorem surv_read {q b C : ℝ} {a : CircleWord} (hq : 0 < q) (ha : a.legal)
    {J : Measure DiskPair} (hJ : DiskSurvival q b C a J) (s : ℝ≥0)
    [IsProbabilityMeasure (J.map pack)] (φ : DiskTest) :
    ∀ᵐ x ∂J.map pack, tsupport (⇑φ) ⊆ (decodeRadial x.1).dom s →
      phaseAt (fieldAt (J.map pack) s (hist s x)) φ =
        charGaussian (against ((decodeRadial x.1).survivorMean a q b C s) φ)
          (greenCov ((decodeRadial x.1).dom s) φ φ) := by
  obtain ⟨hpack, hunpack, hhist, hunp, hae⟩ := run_data hq ha hJ
  have hRS : RecordStop (J.map Prod.fst) Radial.past (fun _ => s) := by
    rw [hJ.2.1.1]
    refine ⟨aemeasurable_const, fun t => ?_⟩
    exact ⟨{_r : Radial | s ≤ t}, @MeasurableSet.const _ (observed _) (s ≤ t),
      ae_of_all _ fun _ => Iff.rfl⟩
  have h := (hJ.2.2.2 (fun _ => s) hRS).2 φ
  rw [← hunp] at h
  have h' := ae_of_ae_map hunpack.aemeasurable h
  rw [hunp] at h'
  filter_upwards [h', field_read hq ha hJ s φ] with x h1 h2 hφ
  rw [← h2]
  exact h1 hφ

theorem common_phase {q b C : ℝ} {a : CircleWord} (hq : 0 < q) (ha : a.legal)
    {J : Measure DiskPair} (hJ : DiskSurvival q b C a J) (s : ℝ≥0)
    [IsProbabilityMeasure (J.map pack)]
    {K : Measure DiskPair} (hK : DiskSurvival q b C a K)
    [IsProbabilityMeasure (K.map pack)] :
    (J.map pack).map (hist s) = (K.map pack).map (hist s) ∧
    ∀ᵐ c ∂(J.map pack).map (hist s),
      agreesOn (fieldAt (J.map pack) s c) (fieldAt (K.map pack) s c)
        ((decodeRadial c).dom s) := by
  obtain ⟨hpack, hunpack, hhist, hunp, hae⟩ := run_data hq ha hJ
  haveI : IsProbabilityMeasure J := hJ.1
  haveI : IsProbabilityMeasure K := hK.1
  have hfst : (J.map pack).map Prod.fst = (K.map pack).map Prod.fst := by
    have he : (Prod.fst ∘ pack) = encodeRadial ∘ (Prod.fst : DiskPair → Radial) := rfl
    rw [Measure.map_map measurable_fst hpack, Measure.map_map measurable_fst hpack, he,
      ← Measure.map_map measurable_encodeRadial measurable_fst,
      ← Measure.map_map measurable_encodeRadial measurable_fst, hJ.2.1.1, hK.2.1.1]
  have hhl : (J.map pack).map (hist s) = (K.map pack).map (hist s) := by
    have he : hist s = stopRadialCode s ∘ (Prod.fst : Run → RadialCode) := rfl
    rw [he, ← Measure.map_map (measurable_stopRadialCode s) measurable_fst,
      ← Measure.map_map (measurable_stopRadialCode s) measurable_fst, hfst]
  refine ⟨hhl, ?_⟩
  have hdom : ∀ c : RadialCode,
      (decodeRadial (stopRadialCode s c)).dom s = (decodeRadial c).dom s := by
    intro c
    refine N27_1.DiskCongr.radialDomain_congr fun r hr => ?_
    have h := congrFun (congrArg Prod.fst (past_of_stopRadialCode c s)) r
    have h' : (decodeRadial c).W (min s r) = (decodeRadial (stopRadialCode s c)).W r := h
    rw [min_eq_right (show r ≤ s from hr)] at h'
    exact h'.symm
  have hfix : ∀ φ : DiskTest, ∀ᵐ c ∂(J.map pack).map (hist s),
      tsupport (⇑φ) ⊆ (decodeRadial c).dom s →
        phaseAt (fieldAt (J.map pack) s c) φ = phaseAt (fieldAt (K.map pack) s c) φ := by
    intro φ
    have h1 := N21_2.ae_map_pred_standard (f := (Prod.fst : Run → RadialCode)) measurable_fst
      (p := fun c => tsupport (⇑φ) ⊆ (decodeRadial c).dom s →
        phaseAt (fieldAt (J.map pack) s (stopRadialCode s c)) φ =
          charGaussian (against ((decodeRadial c).survivorMean a q b C s) φ)
            (greenCov ((decodeRadial c).dom s) φ φ))
      (surv_read hq ha hJ s φ)
    have h2 := N21_2.ae_map_pred_standard (f := (Prod.fst : Run → RadialCode)) measurable_fst
      (p := fun c => tsupport (⇑φ) ⊆ (decodeRadial c).dom s →
        phaseAt (fieldAt (K.map pack) s (stopRadialCode s c)) φ =
          charGaussian (against ((decodeRadial c).survivorMean a q b C s) φ)
            (greenCov ((decodeRadial c).dom s) φ φ))
      (surv_read hq ha hK s φ)
    rw [← hfst] at h2
    have h3 : ∀ᵐ x ∂J.map pack, tsupport (⇑φ) ⊆ (decodeRadial (hist s x)).dom s →
        phaseAt (fieldAt (J.map pack) s (hist s x)) φ =
          phaseAt (fieldAt (K.map pack) s (hist s x)) φ := by
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1,
        ae_of_ae_map measurable_fst.aemeasurable h2] with x hx hy hφ
      have hφ' : tsupport (⇑φ) ⊆ (decodeRadial x.1).dom s := by
        rw [← hdom x.1]; exact hφ
      exact (hx hφ').trans (hy hφ').symm
    exact N21_2.ae_map_pred_standard (hhist s)
      (p := fun c => tsupport (⇑φ) ⊆ (decodeRadial c).dom s →
        phaseAt (fieldAt (J.map pack) s c) φ = phaseAt (fieldAt (K.map pack) s c) φ) h3
  refine dense_phase (ae_of_all _ fun c => ?_) hfix
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  · exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  · exact RadGen.isOpen_radialDomain
      (((decodeRadial_continuous c).1.comp continuous_real_toNNReal).continuousOn)
  · intro z hz
    rw [points_diskWin]
    exact RadSew.radialDomain_subset_D hz

end IGBlueprint.Lib.N24_2
