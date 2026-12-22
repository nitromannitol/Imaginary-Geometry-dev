import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N62_4RestartRead
import IGBlueprint.Lib.N7_3ActiveStep

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric

def runTest (k : ℝ) (s : Side) (N : ℕ) (f : CodedCursor → ℝ) (p : CodedCursor × HField) : ℝ :=
  f (((stepCode k s)^[N] p).1)

def passValue (k : ℝ) (s : Side) (N : ℕ) (f : CodedCursor → ℝ) (p : CodedCursor) : ℝ :=
  ∫ h, runTest k s N f (p,h) ∂p.2.1.field k

/-- The bounded continuation value of one pass is measurable in the cursor. -/
theorem PassValueMeas {k : ℝ} (hk : ordinary k) (s : Side) (N : ℕ) {f : CodedCursor → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ p, |f p| ≤ C) :
    Measurable (runTest k s N f) ∧ Measurable (passValue k s N f) ∧
      (∀ p, |passValue k s N f p| ≤ C) ∧
      (∀ p : CodedCursor, p.2.2.1 = true → passValue k s N f p = f p) ∧
      (∀ p, passValue k s 0 f p = f p) := by
  have hrun : Measurable (runTest k s N f) :=
    hf.comp (measurable_fst.comp ((measurable_stepCode k s).iterate N))
  let κ : Kernel CodedCursor HField := ⟨fun p => p.2.1.field k,
    (measurable_word_field k hk.1).comp (measurable_fst.comp measurable_snd)⟩
  haveI : IsMarkovKernel κ := ⟨fun p => isProbabilityMeasure_word_field hk.1 p.2.1⟩
  have hprob : ∀ p : CodedCursor, IsProbabilityMeasure (p.2.1.field k) := fun p =>
    isProbabilityMeasure_word_field hk.1 p.2.1
  refine ⟨hrun, ?_, ?_, ?_, ?_⟩
  · exact (hrun.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  · intro p
    haveI := hprob p
    have h := norm_integral_le_of_norm_le_const (μ := p.2.1.field k) (C := C)
      (f := fun h => runTest k s N f (p,h))
      (ae_of_all _ fun h => by rw [Real.norm_eq_abs]; exact hb _)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
    exact h
  · intro p hp
    haveI := hprob p
    have h : ∀ h, runTest k s N f (p,h) = f p := by
      intro h
      have hfix : stepCode k s (p,h) = (p,h) := by
        unfold stepCode
        dsimp only
        rw [if_pos hp]
      unfold runTest
      rw [Function.iterate_fixed hfix]
    unfold passValue
    simp only [h, integral_const, probReal_univ, one_smul]
  · intro p
    haveI := hprob p
    have h : ∀ h, runTest k s 0 f (p,h) = f p := fun h => rfl
    unfold passValue
    simp only [h, integral_const, probReal_univ, one_smul]

end IGBlueprint.Lib.N8_1StageAlign
