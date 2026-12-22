import IGBlueprint.Lib.N24_1FinIn
import IGBlueprint.Lib.N23_1AccessAtCut

/-!
# Node 24.1: the exit time of the opening

`exit_spec`: along a generated radial chain started at the driver of the opening, the first time the
chart of the tip has modulus `R` is positive, bounded by `exitBd o`, the modulus is exactly `R`
there, and the pole keeps its clearance up to this time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric
open QuantumZipper (fwdMap fwdHull)
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N24_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath
  IGBlueprint.Lib.ChartPath

theorem f_ne_pole' {o : Opening} (hz : 0 < o.z.im) (w : ℂ) : o.f w ≠ o.poleImage := by
  intro h
  have hP := pole_ne_zero hz
  unfold Opening.f at h
  by_cases hd : w - star o.z = 0
  · rw [hd, div_zero] at h; exact hP h.symm
  · rw [div_eq_iff hd] at h
    have h1 := mul_left_cancel₀ hP h
    have h2 : o.z = star o.z := by linear_combination -h1
    have := congrArg Complex.im h2
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith

theorem f_zero {o : Opening} (hz : 0 < o.z.im) : o.f 0 = cis o.a.w := by
  have h0 := z_ne hz
  have h1 : star o.z ≠ 0 := star_ne_zero.2 h0
  unfold Opening.f Opening.poleImage
  field_simp
  ring

theorem cis_ne_pole {o : Opening} (hz : 0 < o.z.im) : cis o.a.w ≠ o.poleImage := by
  rw [← f_zero hz]; exact f_ne_pole' hz 0

theorem isCompact_image_ball {o : Opening} (hz : 8 * o.R < o.z.im) (hR : 0 < o.R) :
    IsCompact (o.f '' closedBall 0 o.R) := by
  refine (isCompact_closedBall _ _).image_of_continuousOn fun w hw => ?_
  have hd : w - star o.z ≠ 0 := by
    intro h
    rw [mem_closedBall, dist_zero_right] at hw
    have h1 : w = star o.z := by linear_combination h
    have h2 := Complex.abs_im_le_norm w
    rw [h1, Complex.star_def, Complex.conj_im, abs_neg, abs_of_pos (by linarith)] at h2
    rw [h1, Complex.star_def] at hw
    linarith
  unfold Opening.f
  exact ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
    (continuousAt_id.sub continuousAt_const) hd).continuousWithinAt

/-- The regular radial paths of the opening. -/
structure Reg (o : Opening) (r : Radial) : Prop where
  valid : r.valid
  life : r.life = ⊤
  cont : Continuous r.W
  zero : r.W 0 = o.a.w

namespace Reg

variable {o : Opening} {r : Radial} (h : Reg o r)
include h

theorem gen (t : ℝ≥0) : diskGenerated r.W t := h.valid.2 t (by rw [h.life]; exact ENNReal.coe_lt_top)

theorem tip_cont : Continuous (radialTip r.W) := by
  have := h.valid.1
  rw [h.life] at this
  exact continuousOn_univ.1 (this.mono fun t _ => ENNReal.coe_lt_top)

theorem tip_zero : radialTip r.W 0 = cis o.a.w := by
  rw [← h.zero]; exact N23_1.radialTip_at_zero (h.gen 0)

variable (hz : 8 * o.R < o.z.im) (hR : 0 < o.R)
include hz hR

/-- Before the exit the tip does not visit the pole. -/
theorem tip_ne {T : ℝ≥0} (ht : ∀ s < T, ‖o.inv (radialTip r.W s)‖ ≤ o.R) :
    ∀ s ≤ T, radialTip r.W s ≠ o.poleImage := by
  have hz0 : 0 < o.z.im := by linarith
  by_contra hcon
  push_neg at hcon
  obtain ⟨s, hs, hse⟩ := hcon
  set Q := {t : ℝ≥0 | radialTip r.W t = o.poleImage} with hQ
  have hQc : IsClosed Q := isClosed_eq h.tip_cont continuous_const
  have ht₁ := hQc.csInf_mem ⟨s, hse⟩ (OrderBot.bddBelow Q)
  set t₁ := sInf Q with ht₁d
  have hle : t₁ ≤ s := csInf_le (OrderBot.bddBelow Q) hse
  have hpos : 0 < t₁ := by
    rw [pos_iff_ne_zero]
    intro h0
    rw [h0] at ht₁
    exact cis_ne_pole hz0 (h.tip_zero.symm.trans ht₁)
  have hK := isCompact_image_ball hz hR
  have hmem : MapsTo (radialTip r.W) (Iio t₁) (o.f '' closedBall 0 o.R) := by
    intro v hv
    have hne : radialTip r.W v ≠ o.poleImage := fun he =>
      notMem_of_lt_csInf' (s := Q) hv he
    exact ⟨o.inv (radialTip r.W v), by
      rw [mem_closedBall, dist_zero_right]; exact ht v (hv.trans_le (hle.trans hs)),
      f_inv hz0 hne⟩
  have hcl : t₁ ∈ closure (Iio t₁) := by
    rw [closure_Iio' (a := t₁) ⟨0, hpos⟩]; exact self_mem_Iic
  have h1 := hK.isClosed.closure_subset
    (h.tip_cont.continuousWithinAt.mem_closure hcl hmem)
  obtain ⟨w, -, hw⟩ := h1
  exact f_ne_pole' hz0 w (hw.trans ht₁)

theorem inv_cont_at {t : ℝ≥0} (hne : radialTip r.W t ≠ o.poleImage) :
    ContinuousAt (fun s => ‖o.inv (radialTip r.W s)‖) t := by
  unfold Opening.inv
  exact (((h.tip_cont.continuousAt.mul continuousAt_const).sub continuousAt_const).div
    (h.tip_cont.continuousAt.sub continuousAt_const) (sub_ne_zero.2 hne)).norm

theorem exists_exit : {t : ℝ≥0 | o.R ≤ ‖o.inv (r.tip t)‖}.Nonempty := by
  by_contra hcon
  rw [not_nonempty_iff_eq_empty] at hcon
  have hall : ∀ t : ℝ≥0, ‖o.inv (radialTip r.W t)‖ < o.R := fun t => by
    by_contra hc
    have : t ∈ {t : ℝ≥0 | o.R ≤ ‖o.inv (r.tip t)‖} := not_lt.1 hc
    rw [hcon] at this; exact this
  set T : ℝ≥0 := (exitBd o + 1).toNNReal with hT
  have htip : ∀ s ≤ T, radialTip r.W s ≠ o.poleImage ∧ ‖o.inv (radialTip r.W s)‖ ≤ o.R :=
    fun s hs => ⟨h.tip_ne hz hR (T := T) (fun v _ => (hall v).le) s hs, (hall s).le⟩
  have hin := inside_of_tips hz hR h.cont h.zero (fun s _ => h.gen s) htip
  have h2 := (clear_at hz hR h.cont h.zero (h.gen T) htip hin).2.1
  have h3 := Real.le_coe_toNNReal (exitBd o + 1)
  linarith

/-- **The exit of the half disk.** -/
theorem exit_spec : 0 < o.time r ∧ (∀ s < o.time r, ‖o.inv (radialTip r.W s)‖ < o.R) ∧
    ‖o.inv (radialTip r.W (o.time r))‖ = o.R ∧
    (∀ s ≤ o.time r, radialTip r.W s ≠ o.poleImage) := by
  have hz0 : 0 < o.z.im := by linarith
  set Q := {t : ℝ≥0 | o.R ≤ ‖o.inv (r.tip t)‖} with hQ
  have hE : o.time r = sInf Q := rfl
  have hlt : ∀ s < o.time r, ‖o.inv (radialTip r.W s)‖ < o.R := fun s hs => by
    by_contra hc
    exact notMem_of_lt_csInf' (hE ▸ hs) (show s ∈ Q from not_lt.1 hc)
  have hne := h.tip_ne hz hR (T := o.time r) fun s hs => (hlt s hs).le
  have hc := h.inv_cont_at hz hR (hne _ le_rfl)
  have hge : o.R ≤ ‖o.inv (radialTip r.W (o.time r))‖ := by
    have hcl : o.time r ∈ closure Q := by
      rw [hE]; exact csInf_mem_closure (h.exists_exit hz hR) (OrderBot.bddBelow Q)
    exact isClosed_Ici.closure_subset
      (hc.continuousWithinAt.mem_closure hcl fun s hs => hs)
  have hpos : 0 < o.time r := by
    rw [pos_iff_ne_zero]
    intro h0
    rw [h0, h.tip_zero, ← f_zero hz0, inv_f hz0 (by simp), norm_zero] at hge
    linarith
  refine ⟨hpos, hlt, le_antisymm ?_ hge, hne⟩
  have hcl : o.time r ∈ closure (Iio (o.time r)) := by
    rw [closure_Iio' (a := o.time r) ⟨0, hpos⟩]; exact self_mem_Iic
  exact isClosed_Iic.closure_subset
    (hc.continuousWithinAt.mem_closure hcl fun s hs => (hlt s hs).le)

theorem tips {s : ℝ≥0} (hs : s ≤ o.time r) :
    ∀ v ≤ s, radialTip r.W v ≠ o.poleImage ∧ ‖o.inv (radialTip r.W v)‖ ≤ o.R := by
  obtain ⟨-, h1, h2, h3⟩ := h.exit_spec hz hR
  intro v hv
  refine ⟨h3 v (hv.trans hs), ?_⟩
  rcases lt_or_eq_of_le (hv.trans hs) with hlt | heq
  · exact (h1 v hlt).le
  · rw [heq]; exact h2.le

theorem inside {s : ℝ≥0} (hs : s ≤ o.time r) : Inside (eps o) o.pivot (wp r.W) s :=
  inside_of_tips hz hR h.cont h.zero (fun s _ => h.gen s) (h.tips hz hR hs)

theorem clear {s : ℝ≥0} (hs : s ≤ o.time r) :
    Yp (eps o) o.pivot (wp r.W) s ∈ Icc (2 * eps o) (2 * Real.pi - 2 * eps o) ∧
      (s : ℝ) ≤ exitBd o ∧ 7 * o.R ≤ Ao o r.W s ∧
      fwdHull (chordDriver (Ao o r.W) (Co o r.W) (Θo o r.W) r.W (Uo o r.W) s) (Uo o r.W s) ⊆
        closedBall 0 o.R := clear_at hz hR h.cont h.zero (h.gen s)
  (h.tips hz hR hs) (h.inside hz hR hs)

theorem time_le : (o.time r : ℝ) ≤ exitBd o := (h.clear hz hR le_rfl).2.1

theorem window {s : ℝ≥0} (hs : s ≤ o.time r) :
    IsWindow r.W s (Θo o r.W) (Ao o r.W) (Co o r.W) (Uo o r.W) :=
  window_of_inside hz hR h.cont h.zero s.coe_nonneg (h.inside hz hR hs)

end Reg

end IGBlueprint.Lib.N24_1Fin
