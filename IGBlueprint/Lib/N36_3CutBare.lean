import IGBlueprint.Lib.N36_3BranchMeas
import IGBlueprint.Lib.N35_3TurnField
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N21_2FieldSequence
import IGBlueprint.Lib.N27_5PlainSample
import IGBlueprint.Lib.N27_1CapChart

/-!
# Node 36.3: the field read back from the disk

The disk field of an interior target determines the half plane field, and a rotation of a disk
field with a constant is undone by the opposite rotation.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N33_1Fin IGBlueprint.Lib.N35_3

/-- The half plane field of a disk field read at the target `u`. -/
def fromDisk (K : ℝ) (u : ℂ) (f : DiskField) : HField :=
  coordField hWin (N33_1Fin.hd u) (fun y => -(π/2 - 2*(1 - N33_1Fin.hd u y).arg)) (chi K) f

private theorem differentiableOn_hd {u : ℂ} (hu : u ∈ H) :
    DifferentiableOn ℂ (N33_1Fin.hd u) (points hWin) := by
  intro y hy
  have hne : y - star u ≠ 0 := sub_star_ne' hu (subset_closure hy)
  show DifferentiableWithinAt ℂ (fun z => (z - u)/(z - star u)) (points hWin) y
  exact ((differentiableAt_id.sub_const u).div
    (differentiableAt_id.sub_const (star u)) hne).differentiableWithinAt

private theorem injOn_hd {u : ℂ} (hu : u ∈ H) : InjOn (N33_1Fin.hd u) (points hWin) := by
  intro x hx y hy h
  have h2 := congrArg (dh u) h
  rwa [dh_hd hu (sub_star_ne' hu (subset_closure hx)),
    dh_hd hu (sub_star_ne' hu (subset_closure hy))] at h2

private theorem mapsTo_hd {u : ℂ} (hu : u ∈ H) :
    MapsTo (N33_1Fin.hd u) (points hWin) (points dWin) := by
  intro y hy
  rw [points_dWin]
  exact hd_mem_D hu hy

private theorem continuousOn_back {u : ℂ} (hu : u ∈ H) :
    ContinuousOn (fun y => -(π/2 - 2*(1 - N33_1Fin.hd u y).arg)) (points hWin) := by
  have h := continuousOn_turn.comp (differentiableOn_hd hu).continuousOn
    (fun y hy => hd_mem_D hu hy)
  exact h.neg

theorem measurable_fromDisk (K : ℝ) {u : ℂ} (hu : u ∈ H) : Measurable (fromDisk K u) := by
  unfold fromDisk coordField
  exact N27_1.measurable_pullAdd_fixed (differentiableOn_hd hu) (injOn_hd hu) (mapsTo_hd hu)
    (continuousOn_const.mul (continuousOn_back hu))

theorem fromDisk_diskTargetField (K : ℝ) {u : ℂ} (hu : u ∈ H) (h : HField) :
    fromDisk K u (diskTargetField K u h) = h := by
  have hf : DifferentiableOn ℂ (localCoord (diskToHalf u)) (points dWin) := by
    rw [points_dWin]
    intro z hz
    have h1 : DifferentiableAt ℂ (dh u) z := by
      unfold dh
      exact ((differentiableAt_const _).sub
        (differentiableAt_id.mul (differentiableAt_const _))).div
        ((differentiableAt_const _).sub differentiableAt_id) (N33_1Fin.one_sub_ne hz)
    exact (h1.congr_of_eventuallyEq (eventuallyEq_dh hz)).differentiableWithinAt
  have hfi : InjOn (localCoord (diskToHalf u)) (points dWin) := by
    rw [points_dWin]
    intro a ha b hb h
    exact injOn_dh hu ha hb (by rwa [localCoord_diskToHalf ha, localCoord_diskToHalf hb] at h)
  have hfm : MapsTo (localCoord (diskToHalf u)) (points dWin) (points hWin) := by
    intro z hz
    rw [points_dWin] at hz
    rw [localCoord_diskToHalf hz]
    exact dh_mem hu hz
  have ha : ContinuousOn (fun z : ℂ => π/2 - 2*(1-z).arg) (points dWin) := by
    rw [points_dWin]
    exact continuousOn_turn
  have hj : EqOn (localCoord (diskToHalf u) ∘ N33_1Fin.hd u) (fun y => y) (points hWin) := by
    intro y hy
    show localCoord (diskToHalf u) (N33_1Fin.hd u y) = y
    rw [localCoord_diskToHalf (hd_mem_D hu hy), dh_hd hu (sub_star_ne' hu (subset_closure hy))]
  unfold fromDisk diskTargetField
  rw [N14_1.coordField_comp_on (j := fun y => y) (c := fun _ => 0) (chi K) hf hfi hfm ha
    (differentiableOn_hd hu) (injOn_hd hu) (mapsTo_hd hu) (continuousOn_back hu) hj
    (fun y _ => add_neg_cancel _)]
  unfold coordField
  rw [N27_5.pullAdd_id_gen le_rfl _ (fun z => by simp), N21_2.restrictField_self]

theorem diskTargetField_fromDisk (K : ℝ) {u : ℂ} (hu : u ∈ H) (F : DiskField) :
    diskTargetField K u (fromDisk K u F) = F := by
  have hf : DifferentiableOn ℂ (localCoord (diskToHalf u)) (points dWin) := by
    rw [points_dWin]
    intro z hz
    have h1 : DifferentiableAt ℂ (dh u) z := by
      unfold dh
      exact ((differentiableAt_const _).sub
        (differentiableAt_id.mul (differentiableAt_const _))).div
        ((differentiableAt_const _).sub differentiableAt_id) (N33_1Fin.one_sub_ne hz)
    exact (h1.congr_of_eventuallyEq (eventuallyEq_dh hz)).differentiableWithinAt
  have hfi : InjOn (localCoord (diskToHalf u)) (points dWin) := by
    rw [points_dWin]
    intro a ha b hb h
    exact injOn_dh hu ha hb (by rwa [localCoord_diskToHalf ha, localCoord_diskToHalf hb] at h)
  have hfm : MapsTo (localCoord (diskToHalf u)) (points dWin) (points hWin) := by
    intro z hz
    rw [points_dWin] at hz
    rw [localCoord_diskToHalf hz]
    exact dh_mem hu hz
  have ha : ContinuousOn (fun z : ℂ => π/2 - 2*(1-z).arg) (points dWin) := by
    rw [points_dWin]
    exact continuousOn_turn
  have hj : EqOn (N33_1Fin.hd u ∘ localCoord (diskToHalf u)) (fun z => z) (points dWin) := by
    intro z hz
    rw [points_dWin] at hz
    show N33_1Fin.hd u (localCoord (diskToHalf u) z) = z
    rw [localCoord_diskToHalf hz, hd_dh hu (N33_1Fin.one_sub_ne hz)]
  unfold fromDisk diskTargetField
  rw [N14_1.coordField_comp_on (j := fun z => z) (c := fun _ => 0) (chi K) (differentiableOn_hd hu)
    (injOn_hd hu) (mapsTo_hd hu) (continuousOn_back hu) hf hfi hfm ha hj (fun z hz => by
      have h1 := hj hz
      change N33_1Fin.hd u (localCoord (diskToHalf u) z) = z at h1
      show -(π/2 - 2*(1 - N33_1Fin.hd u (localCoord (diskToHalf u) z)).arg)
        + (π/2 - 2*(1-z).arg) = 0
      rw [h1]
      ring)]
  unfold coordField
  rw [N27_5.pullAdd_id_gen le_rfl _ (fun z => by simp), N21_2.restrictField_self]

theorem rotField_back (c κ : ℝ) (g : DiskField) : rotField (-c) (-κ) (rotField c κ g) = g := by
  have hd (e : ℝ) : DifferentiableOn ℂ (fun z => cis (-e) * z) (points dWin) :=
    (differentiable_id.const_mul _).differentiableOn
  have hi (e : ℝ) : InjOn (fun z => cis (-e) * z) (points dWin) := by
    intro a _ b _ h
    have h2 := congrArg (fun z => cis e * z) h
    simpa only [cis_mul_neg] using h2
  have hm (e : ℝ) : MapsTo (fun z => cis (-e) * z) (points dWin) (points dWin) :=
    fun z hz => mem_dWin.2 (rot_mem (mem_dWin.1 hz))
  have hrot (e k : ℝ) (f : DiskField) :
      rotField e k f = coordField dWin (fun z => cis (-e) * z) (fun _ => k) (-1) f := by
    unfold rotField coordField
    congr 1
    funext z
    ring
  have hj : EqOn ((fun z => cis (-c) * z) ∘ fun z => cis (- -c) * z) (fun z => z)
      (points dWin) := by
    intro z _
    show cis (-c) * (cis (- -c) * z) = z
    rw [neg_neg]
    have h := cis_mul_neg (-c) z
    rwa [neg_neg] at h
  rw [hrot, hrot, N14_1.coordField_comp_on (j := fun z => z) (c := fun _ => 0) (-1) (hd c) (hi c)
    (hm c) continuousOn_const (hd (-c)) (hi (-c)) (hm (-c)) continuousOn_const hj
    (fun _ _ => add_neg_cancel _)]
  unfold coordField
  rw [N27_5.pullAdd_id_gen le_rfl _ (fun z => by simp), N21_2.restrictField_self]

end IGBlueprint.Lib.N36_3
