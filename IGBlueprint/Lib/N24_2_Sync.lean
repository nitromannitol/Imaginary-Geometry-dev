import IGBlueprint.Lib.N21_1PairCopies
import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.N24_2_Step
import IGBlueprint.Lib.N24_2_NoSplit

/-! Two solutions on one field with restartable laws have the same driver code. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_2

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

/-- Each of two disk-surviving laws restarts at every time. -/
def Restarts (q b C : ℝ) (a : CircleWord) (J : Measure DiskPair) : Prop :=
  ∃ h : IsProbabilityMeasure (J.map pack), ∀ s, @restartOK a q b C s (J.map pack) h

theorem sync {q b C : ℝ} {a : CircleWord} (hq : 0 < q) (ha : a.legal)
    {J K : Measure DiskPair} (hJ : DiskSurvival q b C a J) (hK : DiskSurvival q b C a K)
    (rJ : Restarts q b C a J) (rK : Restarts q b C a K)
    (L : Measure (Run × Run)) [IsProbabilityMeasure L]
    (hP : L.map Prod.fst = J.map pack) (hQ : L.map Prod.snd = K.map pack)
    (he : ∀ᵐ z ∂L, z.1.2 = z.2.2) : ∀ᵐ z ∂L, z.1.1 = z.2.1 := by
  obtain ⟨iP, rP⟩ := rJ
  obtain ⟨iQ, rQ⟩ := rK
  letI := iP
  letI := iQ
  obtain ⟨hpack, -, hhist, -, hcJ⟩ := run_data hq ha hJ
  obtain ⟨-, -, -, -, hcK⟩ := run_data hq ha hK
  rw [← hP] at hcJ
  rw [← hQ] at hcK
  have h1 := ae_of_ae_map measurable_fst.aemeasurable hcJ
  have h2 := ae_of_ae_map measurable_snd.aemeasurable hcK
  have hclean : ∀ᵐ z ∂L, clean q (b/Real.sqrt q) a (decodeRadial z.1.1) ∧
      clean q (b/Real.sqrt q) a (decodeRadial z.2.1) := by
    filter_upwards [h1, h2] with z hz1 hz2 using ⟨hz1.1, hz2.1⟩
  have hlaw : ∀ s, (J.map pack).map (hist s) = (K.map pack).map (hist s) := by
    intro s
    have hg : Measurable (stopRadialCode s ∘ encodeRadial) :=
      (measurable_stopRadialCode s).comp measurable_encodeRadial
    have key : ∀ M : Measure DiskPair,
        (M.map pack).map (hist s) = (M.map Prod.fst).map (stopRadialCode s ∘ encodeRadial) := by
      intro M
      rw [Measure.map_map (hhist s) hpack, Measure.map_map hg measurable_fst]
      rfl
    rw [key, key, hJ.2.1.1, hK.2.1.1]
  have hstep : ∀ᵐ z ∂L, ∀ i j : ℚ,
      hist (i : ℝ).toNNReal z.1 = hist (i : ℝ).toNNReal z.2 →
      slow (decodeRadial z.1.1).W (i : ℝ).toNNReal (j : ℝ).toNNReal →
      hist ((i : ℝ).toNNReal + (j : ℝ).toNNReal) z.1 =
        hist ((i : ℝ).toNNReal + (j : ℝ).toNNReal) z.2 := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    exact step hq hP hQ he hclean (hlaw _) (rP _) (rQ _) _
  filter_upwards [hstep, hclean, h1, h2] with z hz hc hz1 hz2
  have h := no_split hc.1 hc.2 hz
  have h' := congrArg encodeRadial h
  rwa [hz1.2, hz2.2] at h'

end IGBlueprint.Lib.N24_2
