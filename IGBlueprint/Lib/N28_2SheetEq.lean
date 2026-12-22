import IGBlueprint.Lib.N28_2BridgeDefs
import IGBlueprint.Lib.PlaneAlignment

/-! Two sheets that agree at one point of a disk read the same field there. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

open IGBlueprint.Lib.N27_5

theorem regular_eq {V : Window} {g g' : ℂ → ℝ} (h : ∀ z ∈ points V, g z = g' z) :
    regular V g = regular V g' := by
  have key : ∀ φ : Test V, ∫ z, g z * φ z = ∫ z, g' z * φ z := by
    intro φ
    congr 1
    funext z
    by_cases hz : z ∈ points V
    · rw [h z hz]
    · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h' => hz (φ.tsupport_subset h')
      rw [h0, mul_zero, mul_zero]
  unfold regular
  congr 1
  funext T
  exact propext (forall_congr' fun φ => by rw [key φ])

theorem sheet_eq (p : Seed) {l l' : Sheet} {D : Window} (hD : Disk D) (hz : l.z = l'.z)
    (h : l.«over» D) (h' : l'.«over» D) {w : ℂ} (hw : w ∈ points D) (he : l.log w = l'.log w)
    {U : Window} (g : Fld U) : l.field D p g = l'.field D p g := by
  have hc : IsPreconnected (points D) := by
    obtain ⟨w₀, r, -, hb⟩ := hD
    rw [hb]
    exact (convex_ball _ _).isPreconnected
  have h1 := PlaneTurn.logAt_unique hc (f := fun y => y - l.z) (v := l'.log w) hw
    ⟨h.1, he, h.2⟩
  have h2 := PlaneTurn.logAt_unique hc (f := fun y => y - l.z) (v := l'.log w) hw
    ⟨h'.1, rfl, fun y hy => by rw [h'.2 y hy, hz]⟩
  have hreg : regular D (l.insertion p) = regular D (l'.insertion p) := by
    refine regular_eq fun y hy => ?_
    have h3 : l.log y = l'.log y := (h1 hy).symm.trans (h2 hy)
    simp only [Sheet.insertion, h3]
  simp only [Sheet.field, hreg]

end IGBlueprint.Lib.N28_2
