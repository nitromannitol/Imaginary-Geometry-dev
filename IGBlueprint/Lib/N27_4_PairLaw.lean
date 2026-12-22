import IGBlueprint.Lib.N27_4_SlitDefs
import IGBlueprint.Lib.N27_4_LabelData
import IGBlueprint.Lib.N27_4_LabelSplit
import IGBlueprint.Lib.N27_4TwoSlitCutActive
import IGBlueprint.Lib.N4_1Mk

/-! The conditional law of the field given both slits (Node 27.4, card 117). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem pair_law {k d : ℝ} {s t : ℝ≥0} (hs : 0 < s)
    {S T : HField → Stage} {A B : HField → Window} {M N : HField → HField}
    (ha : SlitData k (refWordL k d) s 0 ((refWordL k d).mean k) ((refWordL k d).field k) S A M)
    (hb : SlitData k (refWordR k d) t d ((refWordL k d).mean k) ((refWordL k d).field k) T B N)
    [IsProbabilityMeasure ((refWordL k d).field k)] :
    let P := (refWordL k d).field k
    let b := Background.proper hWin ((refWordL k d).mean k)
    ∃ J : HField → HField, Measurable J ∧
      SplitMean b P (readSigma P (fun h => ((A h, B h), J h))) id (fun h => A h ⊓ B h) J ∧
      ∀ᵐ h ∂P, let U := A h ⊓ B h
               let R := fun x => ((A x, B x), J x)
               Harmonic (points U) (hvalue (J h)) ∧
                 (condDistrib id R P (R h)).map (restrictField U) = gffLaw U (hvalue (J h)) := by
  intro P b
  have hv : b.valid := by
    refine Or.inl ⟨⟨⟨Complex.I, ?_⟩, LQGMetric.zbAdmissible_of_subset_H subset_rfl⟩, hWin_ne_top,
      (N4_1.mean_spec' k (refWordL k d)).1, rfl⟩
    change 0 < Complex.I.im
    rw [Complex.I_im]
    exact one_pos
  have hl : P = b.law := (if_neg hWin_ne_top).symm
  have hne : ∀ᵐ h ∂P, (points hWin \ points (A h)).Nonempty := by
    filter_upwards [ha.sample] with h h1
    refine ⟨(S h).η s, eta_mem_H_of_pos h1.1.1 h1.1.2.1 h1.1.2.2.1 h1.1.2.2.2.1 h1.1.2.2.2.2.1
      h1.1.2.2.2.2.2.1 h1.1.2.2.2.2.2.2 hs, ?_⟩
    rw [h1.2.1]
    exact fun hq => hq.2 ⟨s, ⟨zero_le, le_rfl⟩, rfl⟩
  have eA : LocalExperiment b P id A :=
    ⟨⟨HField, inferInstance, P⟩, id, M, A,
      ⟨(measurable_id.prodMk ha.window).aemeasurable, rfl⟩, ha.split⟩
  have eB : LocalExperiment b P id B :=
    ⟨⟨HField, inferInstance, P⟩, id, N, B,
      ⟨(measurable_id.prodMk hb.window).aemeasurable, rfl⟩, hb.split⟩
  exact labelled_data hv hl ha.window hb.window ha.sub hb.sub hne eA eB

end IGBlueprint.Lib.N27_4
