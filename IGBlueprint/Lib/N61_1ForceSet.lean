import IGBlueprint.Chordal
import IGBlueprint.Lib.N61_1G
import InteractingSLE.Spec.Ito.Loewner

/-! Express the set used to define the force image in the original
driver up to the fixed cut. -/
set_option autoImplicit false
noncomputable section
open Set
open scoped NNReal
namespace IGBlueprint.Lib.N61_1
open IGBlueprint QuantumZipper

theorem force_read_set (a : Stage) (t : ℝ≥0) (S : Set ℝ) :
    {z : ℝ | ∃ y ∈ S,
      (∃ u, IsForwardSol (fun r : ℝ => a.toDrive.stopW t r.toNNReal) y t u) ∧
      z = (fwdMap (fun r : ℝ => a.toDrive.stopW t r.toNNReal) t y).re} =
    bmap a.toDrive.realDriver t '' (S ∩ alive a.toDrive.realDriver t) := by
  let W := fun r : ℝ => a.toDrive.stopW t r.toNNReal
  have hw : EqOn W a.toDrive.realDriver (Icc 0 (t : ℝ)) := by
    intro r hr
    change a.W (min t r.toNNReal) = a.W r.toNNReal
    rw [min_eq_right (Real.toNNReal_le_iff_le_coe.mpr hr.2)]
  ext z
  change (∃ y ∈ S, (∃ u, IsForwardSol W y t u) ∧ z = (fwdMap W t y).re) ↔ _
  simp only [mem_image,mem_inter_iff,alive,mem_setOf_eq,bmap,
    InteractingSLE.Ito.isForwardSol_iff_of_eqOn hw, InteractingSLE.Ito.fwdMap_congr_of_eqOn hw,
    and_assoc,eq_comm]

end IGBlueprint.Lib.N61_1
