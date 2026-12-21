import IGBlueprint.Lib.N28_1_StartInterior
import IGBlueprint.Lib.N28_1HoldInterior

/-! Q011 A. Carry the original-disk history test through the actual
Markov concatenation and the later stopped turn. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N28_1HeldHistory

open N20_1 N20_1X N20_1Z N28_1InteriorHistory

def heldInterior (s T : ℝ≥0) (δ c ε η : ℝ) : Set Hist :=
  heldStartEvent s T δ c ε η ∩ cut s ⁻¹' interiorHistory s

theorem measurableSet_heldInterior (s T : ℝ≥0) (δ c ε η : ℝ) : MeasurableSet (heldInterior s T δ c ε η) :=
  (measurableSet_heldStartEvent ..).inter ((measurable_cut s) (measurableSet_interiorHistory s))

theorem past_mem_heldInterior {r : Radial} {s T : ℝ≥0} {δ c ε η : ℝ} :
    r.past (s+T)∈heldInterior s T δ c ε η ↔
      r.past s∈startEvent s δ c ∩ interiorHistory s ∧ (r.rest s).past T∈holdEvent T ε η := by
  change (r.past (s+T)∈heldStartEvent s T δ c ε η ∧ cut s (r.past (s+T))∈interiorHistory s)↔_
  rw [past_mem_heldStartEvent,cut_past le_self_add]
  simp only [mem_inter_iff]
  tauto

theorem pos_heldInterior {q ρ μ w x : ℝ} (hq : 0<q) (hρ : -2<ρ)
    (hx : x∈Icc (0:ℝ) (2*Real.pi)) {s T : ℝ≥0} {δ c ε η : ℝ}
    (hδ : δ∈Ioo 0 Real.pi) (hε : 0<ε) (hη : 0<η)
    (hT : ∀ y,|N20_1W.holdGap y T-Real.pi|<η/2)
    (hstart : 0<OneRadial q ρ μ w x ((fun r=>r.past s)⁻¹' (startEvent s δ c∩interiorHistory s))) :
    0<OneRadial q ρ μ w x ((fun r=>r.past (s+T))⁻¹' heldInterior s T δ c ε η) := by
  have hm := (measurable_past T) (measurableSet_holdEvent T ε η)
  have h := concat_pos hq hρ hx s ((measurableSet_startEvent s δ c).inter (measurableSet_interiorHistory s))
    hm hstart (by
      intro r hr
      have hg : r.oneGap s∈Icc δ (2*Real.pi-δ) := by
        simpa [Radial.past,Radial.oneGap] using hr.1.1
      exact holdEvent_pos hq hρ hδ hε hη hg (hT _))
  exact h.trans_le (measure_mono fun _ hr=>past_mem_heldInterior.2 hr)

end IGBlueprint.Lib.N28_1HeldHistory

#print axioms IGBlueprint.Lib.N28_1HeldHistory.heldInterior
#print axioms IGBlueprint.Lib.N28_1HeldHistory.measurableSet_heldInterior
#print axioms IGBlueprint.Lib.N28_1HeldHistory.past_mem_heldInterior
#print axioms IGBlueprint.Lib.N28_1HeldHistory.pos_heldInterior
