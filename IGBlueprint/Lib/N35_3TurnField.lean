import IGBlueprint.Lib.N35_3PoleField
import IGBlueprint.Lib.N35_3DiskField
import IGBlueprint.Lib.N35_3Circular
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N14_1LocalField

/-!
# Node 35.3: the field of an interior target seen from a retargeted word

The point `u` seen after the change of target at `e` is `u' = backChart e u`.  The two charts of
the disk differ by the rotation through `turnC u e`, and the two fields on the disk differ by
that rotation and a constant.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N35_3

/-- The angle between the disk charts at `u` before and after the change of target at `e`. -/
def turnC (u : ℂ) (e : ℝ) : ℝ := 2*(u-e).arg - if 0 < e then 2*π else 0

/-- Rotation of a field on the disk through `c`, with an additive constant. -/
def rotField (c κ : ℝ) (g : DiskField) : DiskField :=
  pullAdd dWin (fun z => cis (-c)*z) (fun _ => κ) g

theorem back_add (e : ℝ) (u : ℂ) :
    backChart e u + e = ((e^2 : ℝ) : ℂ)*((e : ℂ)-u)⁻¹ := by
  unfold backChart
  ring

theorem arg_back {e : ℝ} (he : e ≠ 0) {u : ℂ} (hu : u ∈ H) :
    (backChart e u + e).arg = π - (u-e).arg := by
  have hu' : 0 < u.im := hu
  have him : 0 < (u-e).im := by rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hu'
  have h1 : (e : ℂ)-u = -(u-e) := by ring
  have h2 : ((e : ℂ)-u).arg ≠ π := fun h => by
    have h3 := (Complex.arg_eq_pi_iff.1 h).2
    rw [h1, Complex.neg_im] at h3
    linarith
  rw [back_add, Complex.arg_real_mul _ (pow_pos_of_ne he), Complex.arg_inv, if_neg h2, h1,
    Complex.arg_neg_eq_arg_sub_pi_of_im_pos him]
  ring
where
  pow_pos_of_ne {e : ℝ} (he : e ≠ 0) : 0 < e^2 := by positivity

theorem cis_two_pi_sub (x : ℝ) : cis (x - 2*π) = cis x := by
  have h := N21_1.cis_add (x - 2*π) (2*π*(1 : ℤ))
  rw [N21_1.cis_int, mul_one] at h
  rw [← h]
  congr 1
  push_cast
  ring

/-- The rotation read from the argument of the point after the change of target. -/
theorem cis_turn {e : ℝ} (he : e ≠ 0) {u : ℂ} (hu : u ∈ H) :
    cis (-(2*(backChart e u + e).arg)) = cis (turnC u e) := by
  rw [arg_back he hu, show -(2*(π - (u-e).arg)) = 2*(u-e).arg - 2*π by ring, cis_two_pi_sub]
  unfold turnC
  split_ifs
  · rw [cis_two_pi_sub]
  · rw [sub_zero]

theorem half_out {e : ℝ} (he : e ≠ 0) {u v : ℂ} (hu : u ∈ H) (hv : v ∈ H) :
    halfChart (outChart e u) (outChart e v) =
      halfChart u v*(star (u+e)/(u+e)) := by
  have hu1 := add_ne (e := e) hu
  have hv1 := add_ne (e := e) hv
  have hs1 : (e : ℂ) + star u ≠ 0 := fun h => hu1 (by
    have h2 := congrArg star h
    rwa [star_add, star_star, star_zero, Complex.star_def, Complex.conj_ofReal] at h2)
  have hs2 := sub_star_ne hu hv
  have he' : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 he
  have h3 := sub_star_ne (outChart_mem he hu) (outChart_mem he hv)
  have h4 : star (outChart e u) = e*star u/(e+star u) := by
    rw [outChart_eq hu1, Complex.star_def, map_div₀, map_mul, map_add, Complex.conj_ofReal]
  have h5 : star (u+e) = e + star u := by
    rw [star_add, Complex.star_def, Complex.conj_ofReal, add_comm]
  have h6 : outChart e v - star (outChart e u) =
      e^2*(v - star u)/((e+v)*(e+star u)) := by
    rw [h4, outChart_eq hv1, div_sub_div _ _ hv1 hs1]
    congr 1
    ring
  have h7 : outChart e v - outChart e u = e^2*(v - u)/((e+v)*(e+u)) := by
    rw [outChart_eq hu1, outChart_eq hv1, div_sub_div _ _ hv1 hu1]
    congr 1
    ring
  unfold halfChart
  rw [h6, h7, h5, add_comm u]
  field_simp

/-- The two disk charts differ by a rotation. -/
theorem out_disk {e : ℝ} (he : e ≠ 0) {u : ℂ} (hu : u ∈ H) {z : ℂ} (hz : z ∈ D) :
    outChart e (diskChart (backChart e u) z) = diskChart u (cis (turnC u e)*z) := by
  have hb := backChart_mem he hu
  have hd := diskChart_mem hb hz
  have h1 := half_out he hb hd
  rw [out_back he hu, half_disk hb hz] at h1
  have h2 : star (backChart e u + e)/(backChart e u + e) = cis (turnC u e) := by
    have h3 : backChart e u + e ≠ 0 := by rw [add_comm]; exact add_ne hb
    rw [div_eq_iff h3, star_eq_cis, cis_turn he hu, mul_comm]
  rw [h2, mul_comm] at h1
  rw [← h1, disk_half hu (outChart_mem he hd)]

/-- The two arguments differ by the same angle. -/
theorem arg_turn {e : ℝ} (he : e ≠ 0) {u : ℂ} (hu : u ∈ H) {z : ℂ} (hz : z ∈ D) :
    targetArgument e (diskChart (backChart e u) z) + (π/2 - 2*(1-z).arg) =
      π/2 - 2*(1 - cis (turnC u e)*z).arg + turnC u e := by
  have h1 := arg_disk (backChart_mem he hu) hz (-e)
  rw [Complex.ofReal_neg, sub_neg_eq_add, sub_neg_eq_add, cis_turn he hu, arg_back he hu,
    mul_comm z] at h1
  unfold targetArgument
  rw [h1]
  unfold turnC
  rcases lt_or_gt_of_ne he with h | h
  · rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le)]
    ring
  · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h]
    ring

theorem norm_cis_mul {c : ℝ} {z : ℂ} : ‖cis c*z‖ = ‖z‖ := by
  rw [norm_mul, IGBlueprint.Lib.norm_cis, one_mul]

theorem rot_mem {c : ℝ} {z : ℂ} (hz : z ∈ D) : cis c*z ∈ D := by
  refine mem_ball_zero_iff.2 ?_
  rw [norm_cis_mul]
  exact mem_ball_zero_iff.1 hz

theorem cis_mul_neg (c : ℝ) (z : ℂ) : cis c*(cis (-c)*z) = z := by
  rw [← mul_assoc, ← N21_1.cis_add, add_neg_cancel]
  unfold cis
  simp

theorem mem_dWin {z : ℂ} : z ∈ points dWin ↔ z ∈ D := by
  rw [N21_1Pair.points_diskWin]

/-- The field at `u` is the field at `u'` of the retargeted word, turned. -/
theorem field_turn35 (K : ℝ) {e : ℝ} (he : e ≠ 0) {u : ℂ} (hu : u ∈ H) (h : HField) :
    diskTargetField K u h =
      rotField (turnC u e) (chi K*turnC u e)
        (diskTargetField K (backChart e u) (targetField K e h)) := by
  set u' := backChart e u with hu'
  have hb : u' ∈ H := backChart_mem he hu
  set c := turnC u e with hc
  have hdiff1 : DifferentiableOn ℂ (localCoord (targetMap e)) (points hWin) := fun z hz =>
    ((hasDerivAt_out hz).differentiableAt.congr_of_eventuallyEq
      (local_eventually hz)).differentiableWithinAt
  have hinj1 : InjOn (localCoord (targetMap e)) (points hWin) := fun a ha b hb h => by
    rw [localCoord_target ha, localCoord_target hb] at h
    rw [← back_out he ha, ← back_out he hb, h]
  have hmap1 : MapsTo (localCoord (targetMap e)) (points hWin) (points hWin) := fun z hz => by
    rw [localCoord_target hz]
    exact outChart_mem he hz
  have hcont1 : ContinuousOn (fun z => -chi K*targetArgument e z) (points hWin) := by
    have h : ContinuousOn (fun z : ℂ => (z + e).arg) (points hWin) :=
      (harmonic_argument e).continuousOn
    exact continuousOn_const.mul (continuousOn_const.mul (h.sub continuousOn_const))
  have hdiff2 : DifferentiableOn ℂ (localCoord (diskToHalf u')) (points dWin) := fun z hz =>
    ((hasDerivAt_disk (mem_dWin.1 hz)).differentiableAt.congr_of_eventuallyEq
      (local_disk (mem_dWin.1 hz))).differentiableWithinAt
  have hinj2 : InjOn (localCoord (diskToHalf u')) (points dWin) := fun a ha b hb' h => by
    rw [localCoord_disk (mem_dWin.1 ha), localCoord_disk (mem_dWin.1 hb')] at h
    rw [← half_disk hb (mem_dWin.1 ha), ← half_disk hb (mem_dWin.1 hb'), h]
  have hmap2 : MapsTo (localCoord (diskToHalf u')) (points dWin) (points hWin) := fun z hz => by
    rw [localCoord_disk (mem_dWin.1 hz)]
    exact diskChart_mem hb (mem_dWin.1 hz)
  have hcont2 : ContinuousOn (fun z : ℂ => -chi K*(π/2 - 2*(1-z).arg)) (points dWin) := by
    refine continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul ?_))
    intro z hz
    have h := (N21_3.harmonicAt_arg_one_sub (norm_one (α := ℂ)) (z := z)
      (mem_dWin.1 hz)).1.continuousAt
    simp only [mul_one] at h
    exact h.continuousWithinAt
  have hdiff3 : DifferentiableOn ℂ (fun z : ℂ => cis (-c)*z) (points dWin) :=
    (differentiable_id.const_mul _).differentiableOn
  have hinj3 : InjOn (fun z : ℂ => cis (-c)*z) (points dWin) := fun a _ b _ h => by
    have h2 := congrArg (fun z => cis c*z) h
    simpa only [cis_mul_neg] using h2
  have hmap3 : MapsTo (fun z : ℂ => cis (-c)*z) (points dWin) (points dWin) := fun z hz =>
    mem_dWin.2 (rot_mem (mem_dWin.1 hz))
  have h1 := N4_6FieldCompose.pullAdd_comp hdiff1 hinj1 hmap1 hcont1 hdiff2 hinj2 hmap2 hcont2 h
  have h2 := N4_6FieldCompose.pullAdd_comp (hdiff1.comp hdiff2 hmap2) (hinj1.comp hinj2 hmap2)
    (hmap1.comp hmap2) ((hcont1.comp hdiff2.continuousOn hmap2).add hcont2) hdiff3 hinj3 hmap3
    (continuousOn_const (c := chi K*c)) h
  change pullAdd dWin (localCoord (diskToHalf u)) (fun z => -chi K*(π/2 - 2*(1-z).arg)) h =
    pullAdd dWin (fun z => cis (-c)*z) (fun _ => chi K*c)
      (pullAdd dWin (localCoord (diskToHalf u')) (fun z => -chi K*(π/2 - 2*(1-z).arg))
        (pullAdd hWin (localCoord (targetMap e)) (fun z => -chi K*targetArgument e z) h))
  rw [h1]
  refine Eq.trans ?_ h2.symm
  refine N14_1.pullAdd_congrOn (fun z hz => ?_) (fun z hz => ?_) h
  · have hz' := mem_dWin.1 hz
    have hr : cis (-c)*z ∈ D := rot_mem hz'
    change localCoord (diskToHalf u) z =
      localCoord (targetMap e) (localCoord (diskToHalf u') (cis (-c)*z))
    rw [localCoord_disk hz', localCoord_disk hr, localCoord_target (diskChart_mem hb hr),
      out_disk he hu hr, cis_mul_neg]
  · have hz' := mem_dWin.1 hz
    have hr : cis (-c)*z ∈ D := rot_mem hz'
    have h3 := arg_turn he hu hr
    rw [cis_mul_neg] at h3
    change -chi K*(π/2 - 2*(1-z).arg) =
      -chi K*targetArgument e (localCoord (diskToHalf u') (cis (-c)*z)) +
        -chi K*(π/2 - 2*(1 - cis (-c)*z).arg) + chi K*c
    rw [localCoord_disk hr]
    linear_combination (chi K)*h3

end IGBlueprint.Lib.N35_3
