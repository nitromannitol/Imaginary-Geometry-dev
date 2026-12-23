import IGBlueprint.Lib.N33_1FinDefs
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N24_1FinFld

/-!
# Node 33.1: the chart of an interior target

`dh u z = (u - z ū)/(1 - z)` is `diskToHalf u` in coordinates: a Möbius map of the disc onto the half-plane with inverse
`hd u y = (y - u)/(y - ū)`. The field `diskTargetField` is a measurable function of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N33_1Fin

open IGBlueprint IGBlueprint.Lib

/-- The chart of the interior target `u`. -/
def dh (u z : ℂ) : ℂ := (u - z * star u) / (1 - z)
/-- Its inverse. -/
def hd (u y : ℂ) : ℂ := (y - u) / (y - star u)

theorem mem_D {z : ℂ} : z ∈ D ↔ ‖z‖ < 1 := mem_ball_zero_iff

theorem one_sub_ne {z : ℂ} (hz : z ∈ D) : 1 - z ≠ 0 := fun h => by
  have h1 : z = 1 := by linear_combination -h
  rw [mem_D, h1, norm_one] at hz
  exact lt_irrefl _ hz

theorem diskToHalf_pt {u z : ℂ} (hz : z ≠ 1) : diskToHalf u (pt z) = pt (dh u z) := by
  show (if z = 1 then pole else pt ((u - z * star u) / (1 - z))) = _
  rw [ite_eq_right hz]; rfl

theorem localCoord_diskToHalf {u z : ℂ} (hz : z ∈ D) : localCoord (diskToHalf u) z = dh u z := by
  have h1 : z ≠ 1 := fun h => one_sub_ne hz (by rw [h, sub_self])
  show value (diskToHalf u (pt z)) = _
  rw [diskToHalf_pt h1]; rfl

theorem dh_im {u z : ℂ} : (dh u z).im = u.im * (1 - Complex.normSq z) / Complex.normSq (1 - z) := by
  unfold dh
  rw [Complex.div_im]
  have h1 : (u - z * star u).im = u.im - (z.im * u.re - z.re * u.im) := by
    simp [Complex.mul_im]; ring
  have h2 : (u - z * star u).re = u.re - (z.re * u.re + z.im * u.im) := by
    simp [Complex.mul_re]
  rw [h1, h2]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, Complex.normSq_apply]
  rw [← sub_div]
  congr 1; ring

theorem dh_mem {u z : ℂ} (hu : u ∈ H) (hz : z ∈ D) : dh u z ∈ H := by
  show 0 < (dh u z).im
  rw [dh_im]
  have h1 : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    have := mem_D.1 hz
    nlinarith [norm_nonneg z]
  exact div_pos (mul_pos hu (by linarith)) (Complex.normSq_pos.2 (one_sub_ne hz))

theorem sub_star_ne {u : ℂ} (hu : u ∈ H) : u - star u ≠ 0 := fun h => by
  have h1 := congrArg Complex.im h
  have h2 : (0 : ℝ) < u.im := hu
  simp at h1
  linarith

theorem sub_star_ne' {u y : ℂ} (hu : u ∈ H) (hy : y ∈ closure H) : y - star u ≠ 0 := fun h => by
  have h1 := congrArg Complex.im h
  have h2 : (0 : ℝ) < u.im := hu
  have h3 : 0 ≤ y.im := by
    have h4 : closure H ⊆ {z : ℂ | 0 ≤ z.im} :=
      closure_minimal (fun z (hz : (0 : ℝ) < z.im) => show (0 : ℝ) ≤ z.im from hz.le) (isClosed_le continuous_const Complex.continuous_im)
    exact h4 hy
  simp at h1
  linarith

theorem dh_hd {u y : ℂ} (hu : u ∈ H) (hy : y - star u ≠ 0) : dh u (hd u y) = y := by
  have h0 := sub_star_ne hu
  unfold dh hd
  have h1 : 1 - (y - u) / (y - star u) = (u - star u) / (y - star u) := by field_simp; ring
  rw [h1, div_eq_iff (div_ne_zero h0 hy)]
  field_simp
  ring

theorem hd_dh {u z : ℂ} (hu : u ∈ H) (hz : 1 - z ≠ 0) : hd u (dh u z) = z := by
  have h0 := sub_star_ne hu
  unfold dh hd
  have h1 : (u - z * star u) / (1 - z) - star u = (u - star u) / (1 - z) := by field_simp; ring
  rw [h1, div_eq_iff (div_ne_zero h0 hz)]
  field_simp
  ring

theorem hasDerivAt_dh {u z : ℂ} (hz : 1 - z ≠ 0) : HasDerivAt (dh u) ((u - star u) / (1 - z) ^ 2) z := by
  have h1 : HasDerivAt (fun z : ℂ => u - z * star u) (-(star u)) z := by
    simpa using ((hasDerivAt_id z).mul_const (star u)).const_sub u
  have h2 : HasDerivAt (fun z : ℂ => 1 - z) (-1) z := by simpa using (hasDerivAt_id z).const_sub 1
  refine (h1.div h2 hz).congr_deriv ?_
  congr 1; ring

theorem injOn_dh {u : ℂ} (hu : u ∈ H) : InjOn (dh u) D := fun a ha b hb h => by
  rw [← hd_dh hu (one_sub_ne ha), h, hd_dh hu (one_sub_ne hb)]

theorem points_dWin : points dWin = D := N24_1Fin.coe_dWin

theorem isOpen_D : IsOpen D := Metric.isOpen_ball

theorem eventuallyEq_dh {u z : ℂ} (hz : z ∈ D) : localCoord (diskToHalf u) =ᶠ[𝓝 z] dh u := by
  filter_upwards [isOpen_D.mem_nhds hz] with y hy
  exact localCoord_diskToHalf hy

/-- The lift of the angle in `diskTargetField` is continuous. -/
theorem continuousOn_turn : ContinuousOn (fun z : ℂ => Real.pi / 2 - 2 * (1 - z).arg) D := by
  refine continuousOn_const.sub (continuousOn_const.mul fun z hz => ?_)
  have h1 : 1 - z ∈ Complex.slitPlane := Or.inl (by
    have h2 := (Complex.abs_re_le_norm z).trans_lt (mem_D.1 hz)
    have h3 := (abs_lt.1 h2).2
    simp; exact h3)
  exact ((Complex.continuousAt_arg h1).comp (f := fun z : ℂ => 1 - z)
    (continuous_const.sub continuous_id).continuousAt).continuousWithinAt

theorem measurable_diskTargetField (K : ℝ) {u : ℂ} (hu : u ∈ H) : Measurable (diskTargetField K u) := by
  have hd : DifferentiableOn ℂ (localCoord (diskToHalf u)) (points dWin) := by
    rw [points_dWin]
    exact fun z hz => ((hasDerivAt_dh (one_sub_ne hz)).congr_of_eventuallyEq
      (eventuallyEq_dh hz)).differentiableAt.differentiableWithinAt
  refine N4_1.measurable_pullAdd hd ?_ ?_ ?_ ?_
  · rw [points_dWin]
    exact fun a ha b hb h => injOn_dh hu ha hb (by rwa [localCoord_diskToHalf ha, localCoord_diskToHalf hb] at h)
  · rw [points_dWin]
    exact fun z hz => by rw [localCoord_diskToHalf hz]; exact dh_mem hu hz
  · rw [points_dWin]
    intro z hz
    rw [((hasDerivAt_dh (one_sub_ne hz)).congr_of_eventuallyEq (eventuallyEq_dh hz)).deriv]
    exact div_ne_zero (sub_star_ne hu) (pow_ne_zero _ (one_sub_ne hz))
  · rw [points_dWin]
    exact continuousOn_const.mul continuousOn_turn

end IGBlueprint.Lib.N33_1Fin
