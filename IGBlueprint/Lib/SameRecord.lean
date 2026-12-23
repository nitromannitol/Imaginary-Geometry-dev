import IGBlueprint.S62CornerData

/-!
# Two arrivals with the same landing record

Everything which the stem, the integer and the seam of an arrival determine (`sameSetting`) is the same for both.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.SameRecord

/-- The same parameters and the same landing record. -/
def sameSetting (a a' : Arrival) := a.k = a'.k ∧ a.θ = a'.θ ∧ a.b = a'.b ∧ a.record = a'.record

section
variable {a a' : Arrival} (h : sameSetting a a')
include h

theorem stem_eq : a.stem = a'.stem := congrArg Prod.fst h.2.2.2
theorem index_eq : a.index = a'.index := congrArg (fun x => x.2.1) h.2.2.2
theorem seam_eq : a.seam = a'.seam := congrArg (fun x => x.2.2) h.2.2.2

theorem corners_eq : a.corners = a'.corners := by
  unfold Arrival.corners Arrival.atCorners Arrival.x
  rw [stem_eq h]

theorem port_eq (s : Side) : a.port s = a'.port s := by
  unfold Arrival.port
  rw [corners_eq h]

theorem place_eq (s : Side) : a.place s = a'.place s := by
  unfold Arrival.place Arrival.entry
  rw [stem_eq h, port_eq h]

theorem slitData_eq : a.slitData = a'.slitData := by
  have h1 : a.oldVertex = a'.oldVertex := by
    funext v; unfold Arrival.oldVertex; rw [stem_eq h]
  unfold Arrival.slitData Arrival.angleData
  rw [corners_eq h, stem_eq h, index_eq h, seam_eq h, h.1, h.2.1, h.2.2.1, h1]

theorem viewedData_eq (s : Side) : a.viewedData s = a'.viewedData s := by
  unfold Arrival.viewedData
  rw [slitData_eq h, port_eq h]

theorem cornerShift_eq (s : Side) : a.cornerShift s = a'.cornerShift s := by
  unfold Arrival.cornerShift
  rw [index_eq h, h.1]

theorem turns_eq : a.turns = a'.turns := by unfold Arrival.turns; rw [index_eq h]
theorem chosen_eq : a.chosen = a'.chosen := by unfold Arrival.chosen; rw [index_eq h]
theorem width_eq : a.width = a'.width := by unfold Arrival.width; rw [corners_eq h]
theorem tilt_eq (j : ℕ) : a.tilt j = a'.tilt j := by
  unfold Arrival.tilt; rw [turns_eq h, h.1]

theorem word_eq (j : ℕ) : a.word j = a'.word j := by
  unfold Arrival.word Arrival.data
  rw [viewedData_eq h, chosen_eq h, turns_eq h, tilt_eq h, width_eq h, h.1]

end

end IGBlueprint.Lib.SameRecord
