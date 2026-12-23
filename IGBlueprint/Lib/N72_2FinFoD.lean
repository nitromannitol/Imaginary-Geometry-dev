import IGBlueprint.Lib.N72_2FinFoC
import IGBlueprint.Lib.N24_1FinTime
import IGBlueprint.Lib.N23_1FinFold

/-!
# Node 72.2, FollowStep: the exit of a wide opening

`Wop.time` is the first exit of the chart path from the window `V`; `exit_spec`, and the canonical window up to the exit. The proofs follow
`N24_1FinTime`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N72_2Fin.Fo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.N21_1Pair
open QuantumZipper (fwdMap fwdHull)
open InteractingSLE.MartChar.RealFlow (rightImg)
open IGBlueprint.Lib.N24_1Fin

/-- The first exit from the window. -/
def Wop.time (o : Wop) (r : Radial) : ℝ≥0 := sInf {t | o.inv (r.tip t) ∉ o.V}

theorem inv_im {o : Wop} (g : Geo o) {v : ℂ} (hv : ‖v‖ ≤ 1) (hne : v ≠ o.poleImage) : 0 ≤ (o.inv v).im := by
  have hz := g.z_pos
  have h1 := f_inv hz hne
  set w := o.inv v with hw
  by_contra hc
  rw [not_le] at hc
  by_cases hd : w - star o.z = 0
  · rw [Opening.f, hd, div_zero] at h1
    have h2 : w = 0 := by
      have h3 : o.inv 0 = o.z := by
        have hp := pole_ne_zero hz
        rw [Opening.inv]; field_simp; ring
      rw [hw, ← h1, h3] at hc
      exact absurd hz (not_lt.2 hc.le)
    rw [h2] at hc; simp at hc
  · have h2 : ‖w - o.z‖ ≤ ‖w - star o.z‖ := by
      have h3 : ‖v‖ * ‖w - star o.z‖ = ‖w - o.z‖ := by
        rw [← h1, Opening.f, norm_div, norm_mul, norm_pole hz, one_mul, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hd)]
      rw [← h3]
      exact mul_le_of_le_one_left (norm_nonneg _) hv
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply] at h3
    simp only [Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im] at h3
    nlinarith

theorem isCompact_image_V {o : Wop} (g : Geo o) : IsCompact (o.f '' (closedBall 0 o.R ∩ {w : ℂ | 0 ≤ w.im})) :=
  ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)).image_of_continuousOn
    ((continuousOn_f g.z_pos).mono inter_subset_right)

/-- The regular radial paths of the opening. -/
structure Reg (o : Wop) (r : Radial) : Prop where
  valid : r.valid
  life : r.life = ⊤
  cont : Continuous r.W
  zero : r.W 0 = o.a.w

namespace Reg

variable {o : Wop} {r : Radial} (h : Reg o r)
include h

theorem gen (t : ℝ≥0) : diskGenerated r.W t := h.valid.2 t (by rw [h.life]; exact ENNReal.coe_lt_top)

theorem tip_cont : Continuous (radialTip r.W) := by
  have := h.valid.1
  rw [h.life] at this
  exact continuousOn_univ.1 (this.mono fun t _ => ENNReal.coe_lt_top)

theorem tip_zero : radialTip r.W 0 = cis o.a.w := by
  rw [← h.zero]; exact N23_1.radialTip_at_zero (h.gen 0)

theorem tip_norm (t : ℝ≥0) : ‖radialTip r.W t‖ ≤ 1 := by
  have h1 := N23_1Fin.tip_mem_closure h.cont (h.gen t)
  exact mem_closedBall_zero_iff.1 (closure_ball_subset_closedBall h1)

variable (g : Geo o)
include g

/-- Before the exit the tip does not visit the pole. -/
theorem tip_ne {T : ℝ≥0} (ht : ∀ s < T, o.inv (radialTip r.W s) ∈ o.V) :
    ∀ s ≤ T, radialTip r.W s ≠ o.poleImage := by
  have hz0 := g.z_pos
  by_contra hcon
  push Not at hcon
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
  have hK := isCompact_image_V g
  have hmem : MapsTo (radialTip r.W) (Iio t₁) (o.f '' (closedBall 0 o.R ∩ {w : ℂ | 0 ≤ w.im})) := by
    intro v hv
    have hne : radialTip r.W v ≠ o.poleImage := fun he =>
      notMem_of_lt_csInf' (s := Q) hv he
    exact ⟨o.inv (radialTip r.W v), ⟨g.V_R (ht v (hv.trans_le (hle.trans hs))), inv_im g (h.tip_norm v) hne⟩,
      f_inv hz0 hne⟩
  have hcl : t₁ ∈ closure (Iio t₁) := by
    rw [closure_Iio' (a := t₁) ⟨0, hpos⟩]; exact self_mem_Iic
  have h1 := hK.isClosed.closure_subset
    (h.tip_cont.continuousWithinAt.mem_closure hcl hmem)
  obtain ⟨w, -, hw⟩ := h1
  exact f_ne_pole' hz0 w (hw.trans ht₁)

omit g in
theorem inv_cont_at {t : ℝ≥0} (hne : radialTip r.W t ≠ o.poleImage) :
    ContinuousAt (fun s => o.inv (radialTip r.W s)) t := by
  unfold Opening.inv
  exact ((h.tip_cont.continuousAt.mul continuousAt_const).sub continuousAt_const).div
    (h.tip_cont.continuousAt.sub continuousAt_const) (sub_ne_zero.2 hne)

theorem inv_zero : o.inv (radialTip r.W 0) = 0 := by
  rw [h.tip_zero, ← f_zero g.z_pos, inv_f g.z_pos (by simp)]

/-- Up to the exit the tips are in the compact set. -/
theorem tips_of_V {T : ℝ≥0} (ht : ∀ s < T, o.inv (radialTip r.W s) ∈ o.V) :
    ∀ s ≤ T, radialTip r.W s ≠ o.poleImage ∧ o.inv (radialTip r.W s) ∈ o.K := fun s hs =>
  ⟨h.tip_ne g ht s hs, g.tip_K _ T (fun v hv => (h.inv_cont_at (h.tip_ne g ht v hv.2)).continuousWithinAt)
    (h.inv_zero g) ht s hs⟩

theorem exists_exit : {t : ℝ≥0 | o.inv (r.tip t) ∉ o.V}.Nonempty := by
  by_contra hcon
  rw [not_nonempty_iff_eq_empty] at hcon
  have hall : ∀ t : ℝ≥0, o.inv (radialTip r.W t) ∈ o.V := fun t => by
    by_contra hc
    have : t ∈ {t : ℝ≥0 | o.inv (r.tip t) ∉ o.V} := hc
    rw [hcon] at this; exact this
  set T : ℝ≥0 := (exitBd o + 1).toNNReal with hT
  have htip := h.tips_of_V g (T := T) fun v _ => hall v
  have hin := inside_of_tips g h.cont h.zero (fun s _ => h.gen s) htip
  have h2 := (clear_at g h.cont h.zero (h.gen T) htip hin).2.1
  have h3 := Real.le_coe_toNNReal (exitBd o + 1)
  linarith

/-- **The exit of the window.** -/
theorem exit_spec : 0 < o.time r ∧ (∀ s < o.time r, o.inv (radialTip r.W s) ∈ o.V) ∧
    o.inv (radialTip r.W (o.time r)) ∉ o.V ∧
    (∀ s ≤ o.time r, radialTip r.W s ≠ o.poleImage) := by
  set Q := {t : ℝ≥0 | o.inv (r.tip t) ∉ o.V} with hQ
  have hE : o.time r = sInf Q := rfl
  have hlt : ∀ s < o.time r, o.inv (radialTip r.W s) ∈ o.V := fun s hs => by
    by_contra hc
    exact notMem_of_lt_csInf' (hE ▸ hs) (show s ∈ Q from hc)
  have hne := h.tip_ne g (T := o.time r) hlt
  have hc := h.inv_cont_at (hne _ le_rfl)
  have hge : o.inv (radialTip r.W (o.time r)) ∉ o.V := by
    have hcl : o.time r ∈ closure Q := by
      rw [hE]; exact csInf_mem_closure (h.exists_exit g) (OrderBot.bddBelow Q)
    exact g.V_open.isClosed_compl.closure_subset
      (hc.continuousWithinAt.mem_closure hcl fun s hs => hs)
  have hpos : 0 < o.time r := by
    rw [pos_iff_ne_zero]
    intro h0
    rw [h0, h.inv_zero g] at hge
    exact hge g.V_zero
  exact ⟨hpos, hlt, hge, hne⟩

theorem tips {s : ℝ≥0} (hs : s ≤ o.time r) :
    ∀ v ≤ s, radialTip r.W v ≠ o.poleImage ∧ o.inv (radialTip r.W v) ∈ o.K := fun v hv =>
  h.tips_of_V g (h.exit_spec g).2.1 v (hv.trans hs)

theorem inside {s : ℝ≥0} (hs : s ≤ o.time r) : Inside (eps o) o.pivot (wp r.W) s :=
  inside_of_tips g h.cont h.zero (fun s _ => h.gen s) (h.tips g hs)

theorem clear {s : ℝ≥0} (hs : s ≤ o.time r) :
    Yp (eps o) o.pivot (wp r.W) s ∈ Icc (2 * eps o) (2 * Real.pi - 2 * eps o) ∧
      (s : ℝ) ≤ exitBd o ∧ dl o ≤ Ao o r.W s ∧
      fwdHull (chordDriver (Ao o r.W) (Co o r.W) (Θo o r.W) r.W (Uo o r.W) s) (Uo o r.W s) ⊆
        o.L := clear_at g h.cont h.zero (h.gen s) (h.tips g hs) (h.inside g hs)

theorem time_le : (o.time r : ℝ) ≤ exitBd o := (h.clear g le_rfl).2.1

theorem window {s : ℝ≥0} (hs : s ≤ o.time r) :
    IsWindow r.W s (Θo o r.W) (Ao o r.W) (Co o r.W) (Uo o r.W) :=
  window_of_inside g h.cont h.zero s.coe_nonneg (h.inside g hs)

end Reg

end IGBlueprint.Lib.N72_2Fin.Fo
