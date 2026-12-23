import IGBlueprint.Lib.N80_3FinGrwKey
import IGBlueprint.Lib.N80_3FinLocMrk
import IGBlueprint.Lib.N34_2_Center

/-!
# Node 80.3, `FollowStep`: the radial tip up to time 1

`tip_far`: up to time 1 the tip is outside the hole. `tip_inside`: the tip is inside the disk at some moment of every interval of time.
`tip_moves`: the tip is not constant on an interval. `tip_freeze`: the frozen path has the same tip up to time 1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_3Fin.Fol

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {W : Angle}

theorem tip_far (h : AllGen W) {u : ℝ≥0} (hu : u ≤ 1) : Col.hole < ‖radialTip W u‖ := by
  by_contra hn
  have h1 : radialTip W u ∈ radialDomain W 1 := N34_2.closedBall_subset_dom ⟨W, fun _ => W, ⊤⟩ h.cont 1
    (mem_closedBall_zero_iff.2 (by simpa [Col.hole] using not_lt.1 hn))
  rw [(h.gen0 1).2.2.2.2.2] at h1
  exact (connectedComponentIn_subset _ _ h1).2 ⟨u, ⟨zero_le, hu⟩, rfl⟩

/-- Two times with the same interior tips are equal. -/
theorem time_eq (h : AllGen W) {a b : ℝ≥0} (he : radialTip W '' Icc 0 a ∩ D = radialTip W '' Icc 0 b ∩ D) : a = b :=
  (N24_2.clock h.cont h.cont (h.gen0 _) (h.gen0 _) (Grw.dom_eq (h.gen0 _) (h.gen0 _) he)).1

theorem tip_inside (h : AllGen W) {a b : ℝ≥0} (hab : a < b) : ∃ u ∈ Ioo a b, ‖radialTip W u‖ < 1 := by
  by_contra hn
  push Not at hn
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  obtain ⟨d, hcd, hdb⟩ := exists_between hcb
  refine hcd.ne (time_eq h ?_)
  ext z
  refine ⟨fun ⟨⟨u, hu, hz⟩, hD⟩ => ⟨⟨u, ⟨hu.1, hu.2.trans hcd.le⟩, hz⟩, hD⟩, fun ⟨⟨u, hu, hz⟩, hD⟩ => ?_⟩
  rcases le_or_gt u c with h1 | h1
  · exact ⟨⟨u, ⟨hu.1, h1⟩, hz⟩, hD⟩
  · have h2 := hn u ⟨hac.trans h1, hu.2.trans_lt hdb⟩
    rw [← hz] at hD
    exact absurd (mem_ball_zero_iff.1 hD) (not_lt.2 h2)

theorem tip_moves (h : AllGen W) {a b : ℝ≥0} (hab : a < b) : ∃ u ∈ Icc a b, radialTip W u ≠ radialTip W a := by
  by_contra hn
  push Not at hn
  refine hab.ne (time_eq h ?_)
  ext z
  refine ⟨fun ⟨⟨u, hu, hz⟩, hD⟩ => ⟨⟨u, ⟨hu.1, hu.2.trans hab.le⟩, hz⟩, hD⟩, fun ⟨⟨u, hu, hz⟩, hD⟩ => ⟨?_, hD⟩⟩
  rcases le_or_gt u a with h1 | h1
  · exact ⟨u, ⟨hu.1, h1⟩, hz⟩
  · exact ⟨a, ⟨zero_le, le_rfl⟩, by rw [← hz]; exact (hn u ⟨h1.le, hu.2⟩).symm⟩

theorem freeze_W {r : Radial} (h : Continuous r.W ∧ ∀ i, Continuous (r.V i)) {u : ℝ≥0} (hu : u ≤ 1) : EqOn r.W (Col.freeze r).W (Iic u) :=
  fun s hs => by
    rw [show Col.freeze r = ⟨fun t => r.W (min t 1), fun i t => r.V i (min t 1), ⊤⟩ from ite_eq_left h]
    show r.W s = r.W (min s 1)
    rw [min_eq_left (le_trans hs hu)]

theorem tip_freeze {r : Radial} (h : Continuous r.W ∧ ∀ i, Continuous (r.V i)) {u : ℝ≥0} (hu : u ≤ 1) :
    (Col.freeze r).tip u = radialTip r.W u := by
  have h1 := freeze_W h hu
  show radialInv (Col.freeze r).W u (cis ((Col.freeze r).W u)) = radialInv r.W u (cis (r.W u))
  rw [← N23_1.radialInv_eq_of_prefix h1, ← h1 (mem_Iic.2 le_rfl)]

theorem gen_freeze {r : Radial} (h : Continuous r.W ∧ ∀ i, Continuous (r.V i)) (hA : AllGen r.W) {u : ℝ≥0} (hu : u ≤ 1) :
    diskGenerated (Col.freeze r).W u := N23_1.diskGenerated_of_prefix (freeze_W h hu) (hA.gen0 u)

end IGBlueprint.Lib.N80_3Fin.Fol
