import IGBlueprint.Lib.N21_2Unique
import IGBlueprint.Lib.N25_2Pin

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set Topology

namespace IGBlueprint.Lib.N29_2

open IGBlueprint

/-- The canonical section removes exactly the integer floor of the unit-test height. -/
theorem rep_actual_shift {p : Seed} (hp : p.good) (H : PlaneField) :
    shift (reduceField p.r H).rep ((⌊H (unitTest ⊤) / p.r⌋ : ℤ) * p.r) = H := by
  rw [N21_2.rep_reduce (N21_2.seed_r_pos hp), N21_2.canon, N25_2Pin.shift_shift]
  push_cast
  rw [neg_mul, neg_add_cancel, N25_2Pin.shift_zero]


end IGBlueprint.Lib.N29_2
