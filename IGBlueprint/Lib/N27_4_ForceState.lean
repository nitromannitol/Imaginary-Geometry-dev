import IGBlueprint.Lib.N27_4_SlotDefs
import IGBlueprint.Lib.N27_4_TrackClock
import IGBlueprint.Lib.StrongMarkovWord

/-! The track up to a time determines the restarted word (Node 27.4, card 179). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem force_state {k : ℝ} {w : Word} {a b : Stage} (ha : InnerStage a) (hb : InnerStage b)
    (hpa : SlitPath k w a) (hpb : SlitPath k w b) {t : ℝ≥0} (he : a.track t = b.track t) :
    a.reword w t = b.reword w t := by
  have key : ∀ c : Stage, InnerStage c → SlitPath k w c → StrongMarkov.imgSt w c t =
      InteractingSLE.Theorem14.GW2Bh.imgStateRead w.xL w.xR t c.W := by
    intro c hc hpc
    obtain ⟨B, hB⟩ := hpc
    have hζ : ENNReal.ofReal (t : ℝ) < c.life := by
      rw [hc.2.2.2.1]
      exact ENNReal.ofReal_lt_top
    have hWc : ContinuousOn c.W (Iic t) := hc.2.1.continuousOn
    rw [InteractingSLE.Theorem14.GW2Bh.imgStateRead_eq _ _ hWc]
    unfold StrongMarkov.imgSt InteractingSLE.Theorem14.GW2Sdg.imgState
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
    · exact InteractingSLE.Sec7.SideHeight.vL_eq_neg_rightImg_frozenDrive hB hζ le_rfl i
    · exact InteractingSLE.Sec7.SideHeight.vR_eq_rightImg_frozenDrive hB hζ le_rfl j
  refine StrongMarkov.reword_eq_of_imgSt w ?_
  rw [key a ha hpa, key b hb hpb]
  exact InteractingSLE.Theorem14.GW2Bh.imgStateRead_congr w.xL w.xR t
    (driver_of_track ha hb he)

end IGBlueprint.Lib.N27_4
