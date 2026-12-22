import IGBlueprint.Lib.N27_3_ForceEnd
import IGBlueprint.Lib.N27_3_JointCompletion
import IGBlueprint.Lib.N7_3Base
import IGBlueprint.Lib.N37_3

/-! Node 27.3: completion of the bank read by a shore of a gate pair. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem finishShore {k : ℝ} (hk : flowing k) (g : GatePair) (hg : g.valid k) (p : Shore)
    (e : Side) :
    ∀ᵐ h ∂g.steps.law, ∀ t, ReadsBank k g h e t p →
      ∃ f : HField, restrictField p.W f = p.J (p.R h,h) ∧ (p.R h,f) ∈ p.S ∧
        (weightAt k g e ≤ crit k → ∀ y : ℝ, p.side.sign * p.x < p.side.sign * y →
          realPt y ∉ (graphPath k (p.word (weightAt k g e)) f).trace) := by
  obtain ⟨hb, -, -, -⟩ := hg
  have hm := N42_1WordField.steps_mean_spec hb
  have hmi : LocallyIntegrableOn g.steps.mean (points hWin) :=
    ContinuousOn.locallyIntegrableOn
      (fun z hz => (hm.1 z hz).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet
  have : IsProbabilityMeasure g.steps.law :=
    N25_2.isProbabilityMeasure_gffLaw
      (LQGMetric.zbAdmissible_of_subset_H (U := hWin) subset_rfl) hmi
  have : IsProbabilityMeasure ((p.word (weightAt k g e)).field k) :=
    N7_3Base.isProbabilityMeasure_word_field hk.1 _
  have : Nonempty HField := ⟨0⟩
  have hT : ∀ᵐ f ∂(p.word (weightAt k g e)).field k,
      f ∈ {f : HField | weightAt k g e ≤ crit k → ∀ y : ℝ,
        p.side.sign * p.x < p.side.sign * y →
          realPt y ∉ (graphPath k (p.word (weightAt k g e)) f).trace} := by
    by_cases hc : weightAt k g e ≤ crit k
    · exact (forceEnd hk hc p).mono fun _ h _ => h
    · exact ae_of_all _ fun _ h => absurd h hc
  filter_upwards [joint_completion (P := g.steps.law) (R := p.R) (D := fun h => h)
    p.mr.aemeasurable aemeasurable_id (ν := (p.word (weightAt k g e)).field k)
    (L := restrictField p.W) (N37_3.measurable_restrictField p.sub) p.mj hT p.ms]
    with h hh t hr
  obtain ⟨_, -, hac, hS, -⟩ := hr
  obtain ⟨f, hfT, hfL, hfS⟩ := hh hac hS
  exact ⟨f, hfL, hfS, hfT⟩

end IGBlueprint.Lib.N27_3
