import IGBlueprint.Lib.N30_2AroundBase
import IGBlueprint.Lib.N42_1WordField

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib

theorem ordinary_seed_good {k : ℝ} (hk : flowing k) : (Seed.flow k 0 0).good := by
  refine ⟨hk.1,?_⟩
  simp [Seed.flow]
  linarith [hk.2]

/-- The compact-exit theorem applies to the actual centered half-plane
with the literal finite-step harmonic mean. -/
theorem proper_seed_steps {d : Steps} (hd : d.valid) {z : ℂ} (hz : z∈H) :
    properData (around hWin z) (fun u=>d.mean (u+z)) := by
  have hG : Greenian hWin := ⟨⟨z,hz⟩,LQGMetric.zbAdmissible_of_subset_H subset_rfl⟩
  have htop : hWin ≠ ⊤ := by
    intro h
    have hzero : (0:ℂ) ∈ points hWin := by rw [h];trivial
    change 0 < (0:ℂ).im at hzero
    simp at hzero
  have hc : IsConnected (points hWin) := InteractingSLE.convex_H.isConnected ⟨z,hz⟩
  have hm : Harmonic (points hWin) d.mean := (N42_1WordField.steps_mean_spec hd).1
  simpa only [add_zero] using N30_2Around.properData_around (c:=0) hG htop hc hm hz

end IGBlueprint.Lib.N25_6
