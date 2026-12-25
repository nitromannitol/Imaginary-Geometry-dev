import IGBlueprint.Lib.PrintedR4AGoPieces
import IGBlueprint.Lib.N7_2FinLife
import IGBlueprint.Lib.N10_6Stop
import IGBlueprint.Lib.N10_6FinSeg

/-!
# The ordinary line of a ready word is simple and lives for a positive time
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV.R4A

open IGBlueprint IGBlueprint.Lib

/-- The line sampled from the field of a ready word is continuous, simple and has a positive
lifetime, almost surely. -/
theorem ae_simple_word {k : ℝ} (hk : ordinary k) {w : Word} (hr : w.ready) :
    ∀ᵐ g ∂w.field k, Continuous (sampleStage (k, w, g)).η ∧ 0 < (sampleStage (k, w, g)).life ∧
      InjOn (sampleStage (k, w, g)).η
        {t : ℝ≥0 | (t : ℝ≥0∞) < (sampleStage (k, w, g)).life} := by
  have hS : Sampler sampleStage := N11_4Sca.sampler hk Side.left
  have hSm : Measurable fun g : HField => sampleStage (k, w, g) :=
    hS.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have h1 : ∀ᵐ a ∂stageLaw k w, Continuous a.η ∧ 0 < a.life ∧
      InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) < a.life} := by
    filter_upwards [N7_2Fin.ae_facts hk hr, N10_6.ae_fine hk hr] with a h1 h2
    exact ⟨N2_5.continuous_eta_of_generated h1.2.1, h2.life, h1.2.2.1.1⟩
  rw [← N10_7Fin.sample_law hk hr] at h1
  exact ae_of_ae_map hSm.aemeasurable h1

end IGBlueprint.PrintedIV.R4A
