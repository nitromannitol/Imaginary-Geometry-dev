import IGBlueprint.Lib.N41_1FinWord
import IGBlueprint.Lib.N41_1FinHit
import IGBlueprint.Lib.N41_1FinShrink
import IGBlueprint.Lib.N21_2FinFull

/-! # Node 41.1: the circular word at full collision, without hypotheses -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N41_1Fin
open IGBlueprint IGBlueprint.Lib

theorem restartStep : RestartStep := fun p hp => by
  have h : IsEntrance p (entrance p) := Classical.epsilon_spec (p := IsEntrance p) (N21_2Fin.n21_2 p hp).2
  exact ⟨h.1.1, h.2.2.2⟩

/-- **Node 41.1.** -/
theorem n41_1 (p : Seed) (hp : p.colliding) :
    p.ρ ∈ Ico (crit p.q) (avoid p.q) ∧
    (∀ s n, RecordStop p.rayLaw PlaneRay.past (fun e => e.firstCollision s n)) ∧
    ExteriorRestart p (entrance p) ∧
    (∀ᵐ x ∂entrance p, ∀ s, x.1.lateCollisions p s) ∧
    ∀ z, p.logOffset (deck 1 z) = p.logOffset z - p.r :=
  frozen_of hitStep stopStep shrinkStep wordStep restartStep
    (fun p hp => (N24_5.planeLaw_rayLaw hp).2.1.mono fun _ h => ⟨h.1, h.2.1⟩) p hp

end IGBlueprint.Lib.N41_1Fin
