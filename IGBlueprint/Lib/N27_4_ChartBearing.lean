import IGBlueprint.Lib.N27_4LandingAngle
import IGBlueprint.Lib.N4_2Reflect
import IGBlueprint.Lib.N6_4FieldMob
import IGBlueprint.Lib.N27_4_FarBranch

/-!
# Node 27.4: the bearing from a tip read through a chart

The argument of `w - x` plus the argument of the divided difference of the chart is the bearing of `f w`
from the tip `f x`, normalized at infinity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem charted_bearing {K D : Set ℂ} {R x : ℝ} {f : ℂ → ℂ} {L : ℂ → ℂ → ℝ}
    {a : ℂ → ℝ} (hH : H ⊆ K) (hx : (x : ℂ) ∈ K) (hp : PairLift K f L)
    (hf : ContinuousOn f H) (hm : MapsTo f H D) (hd : D ⊆ H)
    (hc : ContinuousOn a D) (ha : ∀ z ∈ D, ArgOf (a z) (z - f x))
    (hfar : ∀ z ∈ H, R < ‖z‖ → a z = farBearing (f x) z)
    (hR : 2 * ‖f x‖ < R)
    (hY : ∃ Y : ℝ, 0 < Y ∧ R < ‖f ((x : ℂ) + (Y : ℂ) * Complex.I)‖ ∧
      |L x ((x : ℂ) + (Y : ℂ) * Complex.I)| ≤ Real.pi / 2) :
    ∀ w ∈ H, (w - (x : ℂ)).arg + L x w = a (f w) := by
  have hv : Convex ℝ H := convex_halfSpace_im_gt 0
  have him : ∀ w ∈ H, w - (x : ℂ) ∈ H := fun w hw => by
    show 0 < (w - (x : ℂ)).im
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact hw
  have hne : ∀ w ∈ H, w - (x : ℂ) ≠ 0 := fun w hw h => by
    have h1 : 0 < (w - (x : ℂ)).im := him w hw
    rw [h, Complex.zero_im] at h1
    exact lt_irrefl _ h1
  have hxw : ∀ w ∈ H, (x : ℂ) ≠ w := fun w hw h => hne w hw (sub_eq_zero.2 h.symm)
  have c1 : ContinuousOn (fun w : ℂ => (w - (x : ℂ)).arg + L x w) H := by
    refine ContinuousOn.add (fun w hw => ?_) ?_
    · exact (ContinuousAt.comp (f := fun w : ℂ => w - (x : ℂ)) (g := Complex.arg) (x := w)
        (Complex.continuousAt_arg (mem_slitPlane_of_mem_H (him w hw)))
        (continuousAt_id.sub continuousAt_const)).continuousWithinAt
    · exact hp.1.comp (f := fun w : ℂ => ((x : ℂ), w)) (continuousOn_const.prodMk continuousOn_id)
        fun w hw => ⟨hx, hH hw, hxw w hw⟩
  have c2 : ContinuousOn (fun w => a (f w)) H := hc.comp hf hm
  have a1 : ∀ w ∈ H, ArgOf ((w - (x : ℂ)).arg + L x w) (f w - f x) := fun w hw => by
    have h := N29_1.argOf_product (N6_4.argOf_arg (hne w hw)) (hp.2 x hx w (hH hw) (hxw w hw)).1
    have hn := hne w hw
    have h4 : (w - (x : ℂ)) * ((f w - f x) / (w - (x : ℂ))) = f w - f x := by field_simp
    rw [h4] at h
    exact h
  have a2 : ∀ w ∈ H, ArgOf (a (f w)) (f w - f x) := fun w hw => ha (f w) (hm hw)
  obtain ⟨Y, hY0, hYR, hYL⟩ := hY
  let Z : ℂ := (x : ℂ) + (Y : ℂ) * Complex.I
  have hZ : Z ∈ H := by
    show 0 < ((x : ℂ) + (Y : ℂ) * Complex.I).im
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    exact hY0
  have hZa : (Z - (x : ℂ)).arg = Real.pi / 2 := by
    show ((x : ℂ) + (Y : ℂ) * Complex.I - (x : ℂ)).arg = Real.pi / 2
    rw [add_sub_cancel_left, Complex.arg_real_mul _ hY0, Complex.arg_I]
  have hanchor : (Z - (x : ℂ)).arg + L x Z = a (f Z) := by
    refine N27_4LandingAngle.argOf_eq_of_abs (a1 Z hZ) (a2 Z hZ) ?_
    have hfZ : f Z ∈ H := hd (hm hZ)
    have h1 : 0 ≤ (f Z).arg := Complex.arg_nonneg_iff.2 (le_of_lt (show 0 < (f Z).im from hfZ))
    have h2 := Complex.arg_le_pi (f Z)
    have h3 := (N27_4LandingAngle.abs_arg_le_half (far_ratio (hR.trans hYR))).2
    have h4 : |L x Z| ≤ Real.pi / 2 := hYL
    rw [hZa, hfar (f Z) hfZ hYR]
    unfold farBearing
    rw [abs_le] at h3 h4
    rw [abs_lt]
    constructor <;> linarith [Real.pi_pos, h3.1, h3.2, h4.1, h4.2]
  exact fun w hw => N5_3LiftBase.arg_lifts_eqOn hv.isPreconnected (f := fun w => f w - f x)
    c1 c2 a1 a2 hZ hanchor hw

end IGBlueprint.Lib.N27_4
