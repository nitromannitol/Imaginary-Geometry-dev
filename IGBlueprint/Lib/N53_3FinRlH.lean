import IGBlueprint.Lib.N53_3FinRlG
import IGBlueprint.Lib.N53_3FinFlB

/-!
# Node 53.3: the field on the flank as the field of the plane

`hyd_eq`: the field of the cell in the half-plane of the cut is minus the field of the plane, read by the flank with the argument `thF`.
`flank_rd`: so the two critical heights give the heights of the field of the plane at the flank.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_3Fin.Fk

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N53_3Fin.Ba IGBlueprint.Lib.N53_3Fin.Ch
open IGBlueprint.Lib.N53_3Fin.Rd (RdAt HB hb HB_pts HB_le restr)
open IGBlueprint.Lib.N48_2Fin (Fc Ac)
open IGBlueprint.Lib.N53_2Fin (CCut Om Cell Fl lo up Fl_H Fl_diff)
open IGBlueprint.Lib.N46_3Fin.RdX (Et)
open IGBlueprint.Lib.N34_5FinDsk (pull_neg)

variable {l : Lens} {A : Curve} {W K : ℝ} {p : Seed} {T : PlaneField}

theorem ptsH : points hWin = H := rfl

/-- The field of the cell with its sign. -/
theorem signed_eq (hv : l.valid) (hi : InjOn l.project H) : l.signedGap p T =
    -pullAdd hWin (l.project ∘ fun z => -z⁻¹) (fun z => (0 * p.σ - (p.A + p.σ) * (l.liftMap (-z⁻¹)).im - p.b * (l.liftMap (-z⁻¹)).re - p.σ * l.argument (-z⁻¹)) +
      2 * chi p.q * z.arg) T := by
  have hj : DifferentiableOn ℂ (fun z : ℂ => -z⁻¹) (points hWin) := by
    rw [ptsH]; exact (differentiableOn_id.inv fun z hz => N43_5Fin.ne_zero_of_H hz).neg
  have hji : InjOn (fun z : ℂ => -z⁻¹) (points hWin) := fun z _ w _ e => inv_injective (neg_injective e)
  have hjm : MapsTo (fun z : ℂ => -z⁻¹) (points hWin) (points hWin) := by rw [ptsH]; exact fun z hz => N48_2Fin.inv_H hz
  have harg : ContinuousOn Complex.arg (points hWin) := by
    rw [ptsH]; exact argc_cont (fun z hz => le_of_lt hz) fun z hz => N43_5Fin.ne_zero_of_H hz
  have hg1 : ContinuousOn (fun z : ℂ => chi p.q * (π - 2 * z.arg)) (points hWin) := continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul harg))
  have hd := (N34_5FinDsk.lift_conf hv).1
  have hpd : DifferentiableOn ℂ l.project (points hWin) := by rw [ptsH]; exact Complex.differentiable_exp.comp_differentiableOn hd
  have hg0 : ContinuousOn (fun z => 0 * p.σ - (p.A + p.σ) * (l.liftMap z).im - p.b * (l.liftMap z).re - p.σ * l.argument z) (points hWin) := by
    rw [ptsH]
    exact ((continuousOn_const.sub (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hd.continuousOn))).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hd.continuousOn))).sub (continuousOn_const.mul (N34_5FinDsk.arg_lens hv).1)
  unfold Lens.signedGap signedIn
  rw [pull_neg hj hji hjm hg1, N21_2Fin.pullAdd_shift (g := fun z => 2 * chi p.q * z.arg) hj hji hjm (continuousOn_const.mul harg) (π * chi p.q) (π * chi p.q)
    (fun z _ => by show -(chi p.q * (π - 2 * z.arg)) = _; ring), sub_self, N21_2Fin.shift_zero]
  unfold Lens.field
  have hb2 : ContinuousOn (fun z : ℂ => 2 * chi p.q * z.arg) (points hWin) := continuousOn_const.mul harg
  rw [N4_6FieldCompose.pullAdd_comp hpd (by rw [ptsH]; exact hi) (fun _ _ => mem_univ _) hg0 hj hji hjm hb2]

/-- **The field of the cell in the half-plane of the cut.** -/
theorem hyd_eq (hv : l.valid) (hi : InjOn l.project H) (C : CCut A W) (hK : chi K = -chi p.q) :
    A.hydroField K (l.signedGap p T) = -pullAdd hWin (Complex.exp ∘ Fl l A) (Et p (thF l A) (Fl l A)) T := by
  have hc := C.cut.conf
  have hm : MapsTo (Fc A) (points hWin) (points hWin) := by rw [ptsH]; exact fun z hz => N48_2Fin.Fc_mem C.cut hz
  have hd : DifferentiableOn ℂ (Fc A) (points hWin) := by rw [ptsH]; exact hc.1
  have hci : InjOn (Fc A) (points hWin) := by rw [ptsH]; exact hc.2.injOn
  have hac : ContinuousOn (fun z => -chi K * Ac A z) (points hWin) := by rw [ptsH]; exact continuousOn_const.mul C.cut.lift.1
  have hj : DifferentiableOn ℂ (fun z : ℂ => -z⁻¹) (points hWin) := by
    rw [ptsH]; exact (differentiableOn_id.inv fun z hz => N43_5Fin.ne_zero_of_H hz).neg
  have hji : InjOn (fun z : ℂ => -z⁻¹) (points hWin) := fun z _ w _ e => inv_injective (neg_injective e)
  have hjm : MapsTo (fun z : ℂ => -z⁻¹) (points hWin) (points hWin) := by rw [ptsH]; exact fun z hz => N48_2Fin.inv_H hz
  have harg : ContinuousOn Complex.arg (points hWin) := by
    rw [ptsH]; exact argc_cont (fun z hz => le_of_lt hz) fun z hz => N43_5Fin.ne_zero_of_H hz
  have hld := (N34_5FinDsk.lift_conf hv).1
  have hpd : DifferentiableOn ℂ l.project (points hWin) := by rw [ptsH]; exact Complex.differentiable_exp.comp_differentiableOn hld
  have hpi : InjOn l.project (points hWin) := by rw [ptsH]; exact hi
  have hg0 : ContinuousOn (fun z => 0 * p.σ - (p.A + p.σ) * (l.liftMap z).im - p.b * (l.liftMap z).re - p.σ * l.argument z) (points hWin) := by
    rw [ptsH]
    exact ((continuousOn_const.sub (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hld.continuousOn))).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hld.continuousOn))).sub (continuousOn_const.mul (N34_5FinDsk.arg_lens hv).1)
  rw [N48_2Fin.hydroField_eq, signed_eq hv hi]
  unfold coordField
  have hb1 : ContinuousOn (fun z : ℂ => (0 * p.σ - (p.A + p.σ) * (l.liftMap (-z⁻¹)).im - p.b * (l.liftMap (-z⁻¹)).re - p.σ * l.argument (-z⁻¹)) +
      2 * chi p.q * z.arg) (points hWin) := (hg0.comp hj.continuousOn hjm).add (continuousOn_const.mul harg)
  have hb2 : ContinuousOn (fun z => -(-chi K * Ac A z)) (points hWin) := hac.neg
  rw [pull_neg hd hci hm hac, N4_6FieldCompose.pullAdd_comp (hpd.comp hj hjm) (hpi.comp hji hjm) (fun _ _ => mem_univ _) hb1 hd hci hm hb2]
  congr 1
  refine N21_2Fin.pullAdd_congr_window T (fun z hz => ?_) fun z hz => ?_
  · rw [ptsH] at hz
    show Complex.exp (l.liftMap (-(Fc A z)⁻¹)) = Complex.exp (Fl l A z)
    rw [(Fl_H hv C hz).2.1]
  · rw [ptsH] at hz
    unfold N46_3Fin.RdX.Et thF
    rw [(Fl_H hv C hz).2.1, hK, show p.σ = chi p.q from rfl]
    ring

/-- The negative of a boundary value. -/
theorem bv_neg {V : Window} {k : Fld V} {I : Set ℝ} {b : ℝ} (h : boundaryValue (-k) I b) : boundaryValue k I (-b) := fun S h1 h2 h3 Φ h4 h5 => by
  obtain ⟨h6, h7⟩ := h S h1 h2 h3 Φ h4 h5
  refine ⟨h6, ?_⟩
  have h8 := h7.neg
  rw [neg_zero] at h8
  refine h8.congr fun n => ?_
  show -(-(k (asTest V (thinTest (Φ n) n))) - b * ∫ z, Φ n z) = k (asTest V (thinTest (Φ n) n)) - -b * ∫ z, Φ n z
  ring

/-- **From the half-plane field to the field of the plane.** -/
theorem rd_of_moved (hv : l.valid) (hi : InjOn l.project H) (C : CCut A W) (hK : chi K = -chi p.q) (hin : InjOn (Complex.exp ∘ Fl l A) H) {w u₀ u₁ b : ℝ}
    (hb : boundaryValue (moveField hWin (w : ℂ) 0 (A.hydroField K (l.signedGap p T))) (Ioo (u₀ - w) (u₁ - w)) b) {x : ℝ} (hx : x ∈ Ioo u₀ u₁) :
    RdAt T (Complex.exp ∘ Fl l A) (Et p (thF l A) (Fl l A)) x (-b) := by
  have hFd := (Fl_diff hv C).1
  have hed : DifferentiableOn ℂ (Complex.exp ∘ Fl l A) H := Complex.differentiable_exp.comp_differentiableOn hFd
  have hEc : ContinuousOn (Et p (thF l A) (Fl l A)) H := ((continuousOn_const.mul (thF_lift hv C).1).sub
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hFd.continuousOn))).sub (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hFd.continuousOn))
  have m1 : DifferentiableOn ℂ (fun z : ℂ => z + (w : ℂ)) (points hWin) := by fun_prop
  have m2 : InjOn (fun z : ℂ => z + (w : ℂ)) (points hWin) := fun z _ v _ e => add_right_cancel e
  have m3 : MapsTo (fun z : ℂ => z + (w : ℂ)) (points hWin) (points hWin) := by
    rw [ptsH]; intro z hz
    have h1 : 0 < z.im := hz
    show 0 < (z + (w : ℂ)).im; simpa using h1
  have m3' : MapsTo (fun z : ℂ => z + (w : ℂ)) H H := by rw [ptsH] at m3; exact m3
  have hneg : moveField hWin (w : ℂ) 0 (A.hydroField K (l.signedGap p T)) =
      -pullAdd hWin ((Complex.exp ∘ Fl l A) ∘ fun z => z + (w : ℂ)) (fun z => Et p (thF l A) (Fl l A) (z + w) + -0) T := by
    unfold moveField
    rw [hyd_eq hv hi C hK, pull_neg m1 m2 m3 continuousOn_const, N4_6FieldCompose.pullAdd_comp (by rw [ptsH]; exact hed) (by rw [ptsH]; exact hin)
      (fun _ _ => mem_univ _) (by rw [ptsH]; exact hEc) m1 m2 m3 continuousOn_const]
  rw [hneg] at hb
  have hb1 : boundaryValue (pullAdd hWin ((Complex.exp ∘ Fl l A) ∘ fun z => z + (w : ℂ)) (fun z => Et p (thF l A) (Fl l A) (z + w) + -0) T) (Ioo (u₀ - w) (u₁ - w)) (-b) := by
    have := bv_neg hb
    exact this
  -- a half disc at `x - w`
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 isOpen_Ioo (x - w) (⟨by linarith [hx.1], by linarith [hx.2]⟩ : x - w ∈ Ioo (u₀ - w) (u₁ - w))
  rw [Real.ball_eq_Ioo] at hsub
  have n1 : DifferentiableOn ℂ ((Complex.exp ∘ Fl l A) ∘ fun z => z + (w : ℂ)) H := hed.comp (by fun_prop) m3'
  have n2 : InjOn ((Complex.exp ∘ Fl l A) ∘ fun z => z + (w : ℂ)) H := hin.comp (fun z _ v _ e => add_right_cancel e) m3'
  have n3 : ContinuousOn (fun z => Et p (thF l A) (Fl l A) (z + w) + -0) H := (hEc.comp (by fun_prop) m3').add continuousOn_const
  have hle : HB (x - w) ε ≤ hWin := fun z hz => by
    have h1 : z ∈ points (HB (x - w) ε) := hz
    rw [HB_pts] at h1; exact h1.2
  have hR : RdAt T ((Complex.exp ∘ Fl l A) ∘ fun z => z + (w : ℂ)) (fun z => Et p (thF l A) (Fl l A) (z + w) + -0) (x - w) (-b) := by
    refine ⟨ε, hε, n1.mono inter_subset_right, n2.mono inter_subset_right, fun _ _ => mem_univ _, n3.mono inter_subset_right, ?_⟩
    rw [← restr hle (by rw [ptsH]; exact n1) (by rw [ptsH]; exact n2) (fun _ _ => mem_univ _) (by rw [ptsH]; exact n3)]
    exact N62_8Fin.bv_restrict hle (HB_pts _ _) hb1 hsub fun y hy => hy
  have hg := hR.germ (x := x) (κ := fun z => z - w) (R := 1) (γ := fun _ => 0) (c := 0) one_pos ⟨by fun_prop, fun x _ => by simp⟩
    (fun z hz => by have : 0 < z.im := hz.2; simpa using this) (fun z _ hz => by simpa using hz) (by simp) (by push_cast; rfl) continuousOn_const (fun _ _ => rfl)
  rw [add_zero] at hg
  refine hg.congr one_pos (fun z _ => ?_) fun z _ => ?_
  · show _ = Complex.exp (Fl l A (z - w + w)); rw [sub_add_cancel]; rfl
  · show _ = Et p (thF l A) (Fl l A) (z - w + w) + -0 + 0
    rw [sub_add_cancel]; ring

end IGBlueprint.Lib.N53_3Fin.Fk
