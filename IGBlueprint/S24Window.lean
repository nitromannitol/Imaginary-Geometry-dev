import IGBlueprint.S24WindowData
import IGBlueprint.DiskWindow

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 24.1. The graph reads the actual 2R cap. The disk equation
subtracts the difference with the chordal calibration on the anchor. -/
theorem n24_1 :
    (∀ p : Seed, p.good → PlaneWindows p) ∧
    ∀ (q b C : ℝ) (o : Opening), 0 < q → o.valid →
      o.graph q b C (diskK q b C o.a) ∧
      ∀ J, DiskSurvival q b C o.a J → o.graph q b C J := by
  sorry

/-- 24.2. Both the driven trace and the full coupled law are identified. -/
theorem n24_2 (q b C : ℝ) (a : CircleWord) (hq : 0 < q) (ha : a.legal)
    (J : Measure DiskPair) (hJ : DiskSurvival q b C a J) :
    Recovers J Prod.snd Prod.fst ∧ J = diskK q b C a := by
  sorry

end IGBlueprint
