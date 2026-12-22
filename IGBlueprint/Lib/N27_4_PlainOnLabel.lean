import IGBlueprint.Lib.N27_4_ForceState
import IGBlueprint.Lib.N27_4_SlotDefs

/-! One plain interval for all samples of a label (Node 27.4, card 180). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem plain_on_label {k : ℝ} {w : Word} {t : ℝ≥0} (ht : 0 < t)
    {a : Stage} (ha : InnerStage a) (hp : SlitPath k w a)
    {Q : Measure HField} {S : HField → Stage}
    (hg : ∀ᵐ h ∂Q, InnerStage (S h) ∧ SlitPath k w (S h) ∧ (S h).track t = a.track t) :
    ∃ q : ℚ, 0 < (q : ℝ) ∧ ∀ᵐ h ∂Q, PlainWord k q ((S h).reword w t) := by
  obtain ⟨B, hB⟩ := id hp
  have hlt : (t : ℝ≥0∞) < a.life := by
    rw [ha.2.2.2.1]
    exact ENNReal.coe_lt_top
  have hH := eta_mem_H_of_pos ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2.1
    ha.2.2.2.2.2.2 ht
  have hr : (a.reword w t).ready := N15_1M.ready_reword_of_path hB hlt
  obtain ⟨ε, hε, hh⟩ := N5_4.unforced_heights_near_zero hr.1
    (fun e => N6_4.interior_cum_zero ha.1 hB hlt hH e) k
  obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
  refine ⟨q, hq0, hg.mono fun h hh' => ?_⟩
  obtain ⟨g1, g2, g3⟩ := hh'
  rw [force_state g1 ha g2 hp g3]
  exact ⟨hr, fun s hs hs0 => hh s ⟨by linarith [hs.1], hs.2.trans hqε⟩ hs0⟩

end IGBlueprint.Lib.N27_4
