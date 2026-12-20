import IGBlueprint.S21Radial
import IGBlueprint.Marks
import IGBlueprint.Lib.N21_2Complete
import IGBlueprint.Lib.N21_2Unique
import IGBlueprint.Lib.N21_3JointRecordLaw
import IGBlueprint.Lib.N21_3JointVisibleLaw

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def diskReduction (r : ℝ) (x : DiskPair) :=
  (x.1,reduceField r (restrictField punctured x.2))

def ExteriorRestart (p : Seed) (J : Measure (PlanePair p)) :=
  ∃ L, DiskKernels p.q p.b p.C L ∧
    ∀ τ : PlaneRay → ℝ, RecordStop (J.map Prod.fst) PlaneRay.past τ →
      Given J (fun x => x.1.record p.ρ (τ x.1))
        (fun x => (x.1.inward (τ x.1),x.1.rechart p (τ x.1) x.2))
        (fun z => (L z.2.2).map (diskReduction p.r))

def IsEntrance (p : Seed) (J : Measure (PlanePair p)) :=
  Coupling J p.rayLaw (wpField p.r) ∧ PlanePrescription p J ∧
  (∀ᵐ x ∂J, x.1.canonical) ∧ ExteriorRestart p J

def entrance (p : Seed) := Classical.epsilon (IsEntrance p)

/-- 21.2. The regular coordinate h is read as h-A arg-b log by
Seed.total. There is one height quotient, also after disconnection. -/
theorem n21_2 (p : Seed) (hp : p.good) :
    (∃! ν : Measure (WPField p.r), IsWPField ν) ∧
    ∃ J, IsEntrance p J := by
  exact ⟨Lib.N21_2.existsUnique_isWPField_seed hp, Lib.N21_2.exists_complete_entrance p hp⟩

/-- 21.3. No SDE or radial joint restart in the hypothesis. At zero
weight the unmarked law is always fixed. The geometric mark can be
restored from the observed capacity history. -/
theorem n21_3 (p : Seed) (hp : p.good) (J : Measure (PlanePair p))
    (hJ : PlanePrescription p J) :
    J.map (markless p) = (entrance p).map (markless p) ∧
    (p.ρ ≠ 0 ∨ (∀ᵐ x ∂J, x.1.canonical) → J = entrance p) ∧
    (∀ t, Recovers p.rayLaw (fun e => e.unmarked t) (fun e => e.past t)) := by
  have hK : IsEntrance p (entrance p) := Classical.epsilon_spec (n21_2 p hp).2
  obtain ⟨hMark, hFull⟩ := Lib.N21_3.plane_prescription_unique hp hJ hK.2.1
    hK.1.1 hK.2.2.1 (Lib.N21_3.visible_joint_record_law hp hJ hK.2.1 hK.1.1)
  exact ⟨hMark, hFull, Lib.N21_3.recovers_past p hp⟩

end IGBlueprint
