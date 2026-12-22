import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N8_1_MatchInProbability
import IGBlueprint.Lib.N8_1_MarginalTests
import IGBlueprint.Lib.N8_1StageAlign

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem

/-- Tests that converge along aligned stages have converging stage-law integrals. -/
theorem AlignedTests {k : ℝ} (hk : ordinary k) {w : Word} {v : ℕ → Word}
    (hm : Moving w v) (hs : AllowedSplits k w v)
    {f : Stage → ℝ} {g : ℕ → Stage → ℝ} (hf : Measurable f) (hg : ∀ n, Measurable (g n))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C) (hd : ∀ n y, |g n y| ≤ C)
    {P : Stage → Prop} {Q : ℕ → Stage → Prop}
    (hp : ∀ᵐ a ∂stageLaw k w, P a)
    (hq : ∀ n, ∀ᵐ a ∂stageLaw k (v n), Q n a)
    (hlim : ∀ a, P a → ∀ (m : ℕ → ℕ), Tendsto m atTop atTop → ∀ b : ℕ → Stage,
      (∀ j, Q (m j) (b j)) → ∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) →
      (∀ j, AlignAt w (v (m j)) (ε j) a (b j)) →
      Tendsto (fun j => g (m j) (b j)) atTop (𝓝 (f a))) :
    Tendsto (fun n => ∫ a, g n a ∂stageLaw k (v n)) atTop (𝓝 (∫ a, f a ∂stageLaw k w)) := by
  obtain ⟨J, ε, hJ, hε, hhp⟩ := n8_1_clause1_aligned hk hm hs
  have hj : ∀ n, Coupling (J n) (stageLaw k w) (stageLaw k (v n)) := hJ
  haveI : IsProbabilityMeasure (stageLaw k w) :=
    StageLaw.isProbabilityMeasure_of_isStageLaw (N2_6.isStageLaw_stageLaw hk.1 hm.1.1)
  haveI := N2_3.standardBorelSpace_stageCode
  haveI : Nonempty N2_3.StageCode := ⟨N2_3.code (N2_3.decode default)⟩
  have hid : ∀ n, ∀ᵐ a ∂stageLaw k (v n), N2_3.decode (N2_3.code a) = a := fun n =>
    StrongMarkov.ae_decode_stage hk.1 (hm.2.1 n).1
  let R : ℕ → Stage → Stage → Prop := fun n a b => Q n b ∧ AlignAt w (v n) (ε n) a b
  have hloss : Tendsto (fun n => J n {p | ¬ R n p.1 p.2}) atTop (𝓝 0) := by
    have heq : ∀ n, J n {p | ¬ R n p.1 p.2} = J n {p | ¬ AlignAt w (v n) (ε n) p.1 p.2} := by
      intro n
      have hq' : ∀ᵐ p ∂J n, Q n p.2 := by
        have h := hq n
        rw [← (hj n).2] at h
        exact ae_of_ae_map measurable_snd.aemeasurable h
      refine measure_congr ?_
      filter_upwards [hq'] with p hp'
      refine propext ?_
      show ¬ (Q n p.2 ∧ _) ↔ ¬ _
      rw [and_iff_right hp']
    rw [funext heq]
    exact hhp
  refine MarginalTests hj hf hg hC hb hd (fun δ hδ => ?_)
  refine MatchInProbability hj N2_3.measurable_code N2_3.measurable_decode hid hf hg hloss ?_ hδ
  filter_upwards [hp] with a ha m hmt b hR
  exact hlim a ha m hmt b (fun j => (hR j).1) (ε ∘ m) (hε.comp hmt) (fun j => (hR j).2)

end IGBlueprint.Lib.N8_1StageAlign
