import IGBlueprint.Lib.N8_2Down
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# 8.2: measurability of the reading kernel (row 4)

`N8_2Split.nearTop_of_readingTV` asks for `Measurable (readKernel k Φ)`. The kernel sends end data
`r` to the push-forward of the word field of the remaining pass under `Φ (r, ·)`. Its measurability
reduces to three facts about words. N1's 7.3 drafts state each of them exactly
(`board2/n1/n7_3_drafts/N7_3Base.lean`):

* `measurable_passWord_joint k : Measurable fun p : Side × Wall => passWord k p.1 p.2` (line 2104);
* `measurable_word_field k hk : Measurable fun w : Word => w.field k` (line 1514);
* `isProbabilityMeasure_word_field hk w : IsProbabilityMeasure (w.field k)` (line 120, every word).

They enter below as named premises. The rest is Mathlib's s-finite kernel section lemma.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2ReadMeas
open IGBlueprint IGBlueprint.Lib InteractingSLE

/-- **Push-forwards along sections of a measurable map form a measurable family**, for a measurable
family of probability measures. -/
theorem measurable_map_section {R Y Z : Type*} [MeasurableSpace R] [MeasurableSpace Y]
    [MeasurableSpace Z] {κ : R → Measure Y} (hκ : Measurable κ)
    (hp : ∀ r, IsProbabilityMeasure (κ r)) {g : R × Y → Z} (hg : Measurable g) :
    Measurable fun r => (κ r).map fun y => g (r, y) := by
  let K : ProbabilityTheory.Kernel R Y := { toFun := κ, measurable' := hκ }
  haveI : ProbabilityTheory.IsMarkovKernel K := ⟨hp⟩
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have e : (fun r => ((κ r).map fun y => g (r, y)) S) =
      fun r => K r (Prod.mk r ⁻¹' (g ⁻¹' S)) := by
    funext r
    rw [Measure.map_apply (f := fun y => g (r, y)) (hg.comp measurable_prodMk_left) hS]
    rfl
  rw [e]
  exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (hg hS)

/-- **Row 4: the reading kernel is measurable**, from N1's three word facts. -/
theorem measurable_readKernel {k : ℝ}
    (hPW : Measurable fun p : Side × Wall => passWord k p.1 p.2)
    (hF : Measurable fun w : Word => w.field k)
    (hprob : ∀ w : Word, IsProbabilityMeasure (w.field k))
    {Φ : N8_2Down.UpData × HField → Curve} (hΦ : Measurable Φ) :
    Measurable (N8_2Down.readKernel k Φ) := by
  have hκ : Measurable fun r : N8_2Down.UpData => (passWord k r.2.2.1 r.2.2.2).field k :=
    hF.comp (hPW.comp measurable_snd.snd)
  exact measurable_map_section hκ (fun r => hprob _) hΦ

end IGBlueprint.Lib.N8_2ReadMeas
