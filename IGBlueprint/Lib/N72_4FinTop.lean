import IGBlueprint.Lib.N72_4FinAsm
import IGBlueprint.Lib.N72_4FinHrdAsm
import IGBlueprint.Lib.N72_4FinMiu
import IGBlueprint.Lib.N72_4FinGeo
import IGBlueprint.Lib.N72_3FinEnd

/-!
# Node 72.4: the node from the open steps

`GapUp`: the upper bound of the gap of a wall which is visited. `LandEnd`: the ends of the excursions are not in a given null set. `n72_4_of_steps`: the
statement from the inputs of 72.3 and the six open steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit Rec hK0)
open IGBlueprint.Lib.N72_3Fin.Roo (ae_whole nearStep)

/-- **A visited wall has a small gap.** -/
def GapUp : Prop := ∀ p, Fit p → ∀ w, ∀ᵐ u ∂one p w, ∀ d, Fut p u d → ∀ s j, 1 ≤ j → 0 < gap p s j → (d.trueVisits s j).Nonempty → gap p s j < 2 * lam p.K

/-- **The ends of the excursions.** -/
def LandEnd : Prop := ∀ p, Fit p → ∀ w, ∀ N : Set ℝ, volume N = 0 → ∀ᵐ u ∂one p w, ∀ d, Fut p u d →
  ∀ s j t, 1 ≤ j → excursionRecord d s j t → d.reading s t ∉ N

theorem geoStep_of (h : GapUp) : GeoStep := by
  intro p hF w
  have h00 : (0 : ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, by positivity⟩
  filter_upwards [h p hF w, one_ae_path hF ((nearStep _ _ (-p.b / Real.sqrt p.K) w hF.1.1 (N72_3Fin.crit_le hF) hF.2.2).and
    (ae_whole (hK0 hF) (N72_3Fin.low hF) h00))] with u h1 ⟨h2, h3, h4⟩ d hd
  exact ⟨fun s j hj he hv => ⟨⟨gap_pos hF hj he, h1 d hd s j hj (gap_pos hF hj he) hv⟩, anti hd s hj⟩, fun _ => near_end hd h2 h3⟩

theorem landStep_of (h : LandEnd) : LandStep := by
  intro p hF w N hN
  filter_upwards [foot_null hF w hN, h p hF w N hN] with u h1 h2 d hd
  exact ⟨h1 d hd, h2 d hd⟩

/-- **72.4 from the open steps** and the inputs of 72.3. -/
theorem n72_4_of_steps (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
    (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1)
    (s1 : GapUp) (s2 : LandEnd) (s3 : SeenStep) (s4 : GateEndStep) (s5 : GateAeStep) (s6 : TrapStep) : Statement := by
  have h72 := N72_2Fin.n72_2_of h42
  have hu := N72_3Fin.used_of h72
  have hold := N72_3Fin.oldStep_of (N72_3Fin.soundStep_of hu) (N72_3Fin.denseStep_of h72 hu) (N72_3Fin.bandStep_of hu N72_3Fin.lapStep) N72_3Fin.nullStep
  have hG := geoStep_of s1
  exact statement_of_steps (N72_3Fin.Rec4.rooted hu hold (N72_3Fin.Roo.rootStep_of hs h2 h3 h4 h25 h35 h42 h46 N72_3Fin.Cfg.cfgStep)) (fibStep hu) hG (landStep_of s2)
    (ordStep_of s3 s4) (probeStep_of hG s3 s5 s6)

end IGBlueprint.Lib.N72_4Fin
