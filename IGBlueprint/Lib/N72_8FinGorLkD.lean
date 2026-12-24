import IGBlueprint.Lib.N72_8FinGorDefs
import IGBlueprint.Lib.N72_8FinGorLkA
import IGBlueprint.Lib.N72_6FinCarFld

/-!
# Node 72.8, `LookStep`: the field of the walk near a real point

`look_fld`: near the real point `y` the field of the walk is the field `base` of the plane of the curve, in the map `φ` with the turn `a`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (passageField)
open IGBlueprint.Lib.N46_3Fin (dpts)
open IGBlueprint.Lib.N61_3Fin (pts win_sub)
open IGBlueprint.Lib.N72_6Fin.Car (padd passage_eq proj_val turn_neg padd_cont)
open IGBlueprint.Lib.N72_6Fin (cone_pt)

variable {p : ConeProfile} {x : DiskPair} {f : SphereMap} {a : ℂ → ℝ} {U : Region} {y ρ z δ : ℝ} {φ : ℂ → ℂ} {n : ℤ} {V : Window} {G : HField}

theorem h_ne {w : ℂ} (hw : w ∈ H) : w ≠ 0 := fun h => by rw [h] at hw; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hw)

theorem cone_loc {w : ℂ} (hw : w ∈ H) : localCoord coneProjection w = Complex.exp (coverTurn w) := by
  show value (coneProjection (pt w)) = _
  rw [cone_pt (h_ne hw)]; rfl

theorem cone_disk {w : ℂ} (hw : w ∈ H) : Complex.exp (coverTurn w) ∈ points dWin := by
  rw [dpts]
  show _ ∈ Metric.ball (0 : ℂ) 1
  rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp]; exact turn_neg hw

/-- **The field of the walk near a real point.** -/
theorem look_fld (h3 : ∀ w ∈ H, f (pt w) = pt (localCoord f w)) (hd : DifferentiableOn ℂ (localCoord f) H) (hm : MapsTo (localCoord f) H H)
    (hi : InjOn (localCoord f) H) (hfU : ∀ w ∈ H, f (pt w) ∈ U) (hUi : InjOn coneProjection U) (ha : ContinuousOn a H) (E : Ext f a y ρ φ n)
    (hVH : V ≤ hWin) (hV : H ∩ ball (y : ℂ) ρ ⊆ points V) (hG : restrictField V G = restrictField V (passageField p x f a))
    (hφ : ∀ w ∈ ball (y : ℂ) ρ, w ∈ H → φ w ∈ ball (z : ℂ) δ) (hδ : InjOn (localCoord coneProjection) (H ∩ ball (z : ℂ) δ)) :
    restrictField (win (H ∩ ball (y : ℂ) ρ)) G = coordField (win (H ∩ ball (y : ℂ) ρ)) φ a (chi (dual p.K)) (base p x (win (H ∩ ball (z : ℂ) δ))) := by
  set W' := win (H ∩ ball (y : ℂ) ρ) with hW'
  set W := win (H ∩ ball (z : ℂ) δ) with hW
  have pW' : points W' = H ∩ ball (y : ℂ) ρ := pts isOpen_ball
  have pW : points W = H ∩ ball (z : ℂ) δ := pts isOpen_ball
  have sW' : points W' ⊆ H := by rw [pW']; exact inter_subset_left
  have sV : W' ≤ V := fun w hw => by
    have h1 : w ∈ points W' := hw
    rw [pW'] at h1; exact hV h1
  have q2 : DifferentiableOn ℂ (localCoord (coneProjection ∘ f)) (points hWin) :=
    (((differentiableOn_const _).div hd fun y hy => h_ne (hm hy)).cexp).congr fun z hz => proj_val h3 hm hz
  have q3 : MapsTo (localCoord (coneProjection ∘ f)) (points hWin) (points dWin) := fun w hw => by
    rw [proj_val h3 hm hw]; exact cone_disk (hm hw)
  have q4 : InjOn (localCoord (coneProjection ∘ f)) (points hWin) := fun w hw w' hw' e => by
    rw [proj_val h3 hm hw, proj_val h3 hm hw'] at e
    refine hi hw hw' (OnePoint.coe_injective ((h3 w hw).symm.trans ((hUi (hfU w hw) (hfU w' hw') ?_).trans (h3 w' hw'))))
    rw [h3 w hw, h3 w' hw', cone_pt (h_ne (hm hw)), cone_pt (h_ne (hm hw')), e]
  have hsub : W' ≤ hWin := win_sub isOpen_ball
  have e1 : restrictField W' G = pullAdd W' (localCoord (coneProjection ∘ f)) (padd p f a) (-x.2) := by
    rw [← N21_2.restrictField_trans sV hVH, hG, N21_2.restrictField_trans sV hVH, passage_eq]
    exact N21_2.restrictField_pullAdd hsub q2 q4 q3 (padd_cont hd hm ha) _
  have c1 : ∀ w ∈ H, DifferentiableAt ℂ coverTurn w := fun w hw => (differentiableAt_const _).div differentiableAt_id (h_ne hw)
  have c2 : DifferentiableOn ℂ (localCoord coneProjection) (points W) := by
    rw [pW]
    exact DifferentiableOn.congr (fun w hw => (c1 w hw.1).cexp.differentiableWithinAt) fun w hw => cone_loc hw.1
  have c3 : MapsTo (localCoord coneProjection) (points W) (points dWin) := fun w hw => by
    rw [pW] at hw; rw [cone_loc hw.1]; exact cone_disk hw.1
  have c4 : ContinuousOn (fun z : ℂ => period (dual p.K) / 2 - chi (dual p.K) * (π / 2 - 2 * z.arg + (coverTurn z).im) - p.circular.strength p.K * (coverTurn z).im
      + p.b * (coverTurn z).re) (points W) := by
    have d1 : ContinuousOn coverTurn (points W) := fun w hw => (c1 w (by rw [pW] at hw; exact hw.1)).continuousAt.continuousWithinAt
    have d2 : ContinuousOn (fun z : ℂ => z.arg) (points W) := N57_2Fin.arg_contH.mono (by rw [pW]; exact inter_subset_left)
    exact ((continuousOn_const.sub (continuousOn_const.mul ((continuousOn_const.sub (continuousOn_const.mul d2)).add (Complex.continuous_im.comp_continuousOn d1)))).sub
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn d1))).add (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn d1))
  have sb : points W' ⊆ ball (y : ℂ) ρ := by rw [pW']; exact inter_subset_right
  have mφ : MapsTo φ (points W') (points W) := fun w hw => by
    rw [pW]; exact ⟨E.up w (sb hw) (sW' hw), hφ w (sb hw) (sW' hw)⟩
  rw [e1]
  show _ = pullAdd W' φ (fun z => -chi (dual p.K) * a z) (pullAdd W (localCoord coneProjection) _ (-x.2))
  have c5 : ContinuousOn (fun w => -chi (dual p.K) * a w) (points W') := continuousOn_const.mul (ha.mono sW')
  rw [N4_6FieldCompose.pullAdd_comp c2 (by rw [pW]; exact hδ) c3 c4 (E.diff.mono sb) (E.inj.mono sb) mφ c5]
  refine N21_2Fin.pullAdd_congr_window _ (fun w hw => ?_) fun w hw => ?_
  · have h4 := E.eq w (sb hw) (le_of_lt (sW' hw))
    show _ = localCoord coneProjection (φ w)
    rw [proj_val h3 hm (sW' hw), h4, cone_loc (hm (sW' hw))]
  · have h4 := E.eq w (sb hw) (le_of_lt (sW' hw))
    unfold padd
    dsimp only
    rw [h4]; ring

end IGBlueprint.Lib.N72_8Fin
