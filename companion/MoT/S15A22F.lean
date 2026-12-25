import MoT.S08BB
import MoT.S15A22B
import MoT.S15A22D
import MoT.Sk15Def

/-!
# 15.A22, part F: the chord at its contacts

For a chord `a` with the driver `w = drv a` and its clock `ℓ`. `T = cT ℓ a v` is a contact, `y = x_v` its place. A point `q > 0` is swallowed at `T` if `q ≤ y` (`gp_dead`)
and alive if `q > y` (`gp_live`). So the density of 15.A1 is the martingale at `T` (`density_eq`), and the swallowing times of points `q ↑ x_s` tend to `T_s`
if `s` carries no gap (`sw_near`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A22

open InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow
open MoT.Anc MoT.Anc8 MoT.S08A MoT.Sk15

variable {a : Stage} {t : ℝ≥0} {q x β : ℝ} {ℓ : Stage → ℝ≥0 → ℝ≥0} {v s : ℝ≥0}

/-- What is known of a sample of the forward law, with its clock. -/
structure Gd (β : ℝ) (ℓ : Stage → ℝ≥0 → ℝ≥0) (a : Stage) : Prop where
  chord : Chord a
  clock : Lev.IsClock (contactTimes a) (ℓ a)
  gap : Lev.GapClock β (contactTimes a) (ℓ a)

theorem gap0_drv (h : Chord a) (t : ℝ≥0) : gap0 (drv a) t = a.V .right 0 t - a.W t := by
  rw [gap0_apply, im_apply, rl_drv h.shore.cont, drv_eq h.shore.cont, h.force]

theorem zeros_gap0 (h : Chord a) : {t | gap0 (drv a) t = 0} = contactTimes a := by
  ext t; simp only [mem_ofPred_eq, gap0_drv h, sub_eq_zero]; rfl

theorem lcl_eq (h : Gd β ℓ a) (t : ℝ≥0) : lcl β (drv a) t = ℓ a t := S08I.clk_eq (by rw [zeros_gap0 h.chord]; exact h.gap) t

theorem im_contact (h : Chord a) (ht : t ∈ contactTimes a) : im 0 (drv a) t = drv a t := by
  have : gap0 (drv a) t = 0 := (Set.ext_iff.1 (zeros_gap0 h) t).2 ht
  rw [gap0_apply] at this; linarith

theorem im_zero_iff (h : Chord a) : t ∈ contactTimes a ↔ (a.η t).im = 0 := mem_zeros h

/-- A swallowed point. -/
theorem gp_dead (h : Chord a) (ht : t ∈ contactTimes a) (h0 : 0 < q) (hq : q ≤ (a.η t).re) : gp q (drv a) t = 0 := by
  have hi := (im_zero_iff h).1 ht
  have hp : 0 < (a.η t).re := h0.trans_le hq
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne bot_le fun e => hp.ne' ?_
    rw [← e, h.start]; rfl
  have ht0' : (0 : ℝ) < t := ht0
  have key := InteractingSLE.Theorem14.GW2Bh.rightImg_eq_of_alive_tip h.shore.cW (S08B.W0 h) ht0' (S08B.traceLT h _)
    (h.cont.comp continuous_real_toNNReal).continuousOn (by simpa using hi) (x₀ := (a.η t).re) hp (by simp)
    (fun s hs => InteractingSLE.Theorem14.GW2Bh.alive_of_traceLT_off h.shore.cW (S08B.W0 h) (S08B.traceLT h t) hs.1 hs.2 hp fun r hr x hx e => by
      have h2 : r.toNNReal < t := (Real.toNNReal_lt_iff_lt_coe hr.1).2 (hr.2.trans_lt hs.2)
      have e : a.η r.toNNReal = x := e
      have h3 := h.re_lt h2 (by rw [e]; simp) hi
      rw [e, Complex.ofReal_re] at h3
      exact absurd (show (a.η t).re ≤ x from hx) (not_le.2 h3)) (x := q) (by simpa using hq)
  rw [gp_apply, im_contact h ht, im_apply, rl_drv h.shore.cont, sub_eq_zero, drv_eq h.shore.cont]
  refine Eq.trans key ?_
  show a.W _ = a.W _
  rw [Real.toNNReal_coe]

/-- A point which is alive. -/
theorem gp_live (h : Chord a) (ht : t ∈ contactTimes a) (hq : (a.η t).re < q) : gp q (drv a) t ≠ 0 := by
  have hi := (im_zero_iff h).1 ht
  have h0 : 0 < q := (h.re_nonneg hi).trans_lt hq
  refine ((gp_pos_iff h0).2 ?_).ne'
  rw [rl_drv h.shore.cont]
  refine InteractingSLE.Theorem14.GW2Bh.alive_of_traceLT_off h.shore.cW (S08B.W0 h) (S08B.traceLT h (t + 1)) t.coe_nonneg (by linarith) h0 fun s hs r hr e => ?_
  have e : a.η s.toNNReal = r := e
  have h1 : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
  have h2 : (a.η s.toNNReal).re ≤ (a.η t).re := by
    rcases h1.eq_or_lt with h2 | h2
    · rw [h2]
    · exact (h.re_lt h2 (by rw [e]; simp) hi).le
  rw [e, Complex.ofReal_re] at h2
  linarith

/-! ## The clock -/

theorem cT_mem (h : Gd β ℓ a) (v : ℝ≥0) : cT ℓ a v ∈ contactTimes a := (S08I.invR_spec h.clock v).2

theorem ell_cT (h : Gd β ℓ a) (v : ℝ≥0) : ℓ a (cT ℓ a v) = v := (S08I.invR_spec h.clock v).1

theorem lt_ell (h : Gd β ℓ a) (ht : cT ℓ a v < t) : v < ℓ a t := by
  obtain ⟨u, hu, hut⟩ := exists_lt_of_csInf_lt (show {t | v < ℓ a t}.Nonempty from (h.clock.top.eventually_gt_atTop v).exists) ht
  exact lt_of_lt_of_le hu (h.clock.mono hut.le)

theorem le_cT (h : Gd β ℓ a) (ht : ℓ a t ≤ v) : t ≤ cT ℓ a v := not_lt.1 fun h1 => (lt_ell h h1).not_ge ht

theorem lt_cT (h : Gd β ℓ a) (ht : ℓ a t < v) : t < cT ℓ a v := (le_cT h ht.le).lt_of_ne fun e => ht.ne (by rw [e, ell_cT h])

theorem cX_nonneg (h : Gd β ℓ a) (v : ℝ≥0) : 0 ≤ cX ℓ a v := h.chord.re_nonneg ((im_zero_iff h.chord).1 (cT_mem h v))

theorem cX_lt (h : Gd β ℓ a) (hsv : s < v) : cX ℓ a s < cX ℓ a v :=
  h.chord.re_lt (lt_cT h ((ell_cT h s).trans_lt hsv)) ((im_zero_iff h.chord).1 (cT_mem h s)) ((im_zero_iff h.chord).1 (cT_mem h v))

theorem eta_cT (h : Gd β ℓ a) (v : ℝ≥0) : a.η (cT ℓ a v) = (cX ℓ a v : ℝ) := real_eq ((im_zero_iff h.chord).1 (cT_mem h v))

theorem gp_cT_dead (h : Gd β ℓ a) (h0 : 0 < q) (hq : q ≤ cX ℓ a v) : gp q (drv a) (cT ℓ a v) = 0 := gp_dead h.chord (cT_mem h v) h0 hq

theorem gp_cT_live (h : Gd β ℓ a) (hq : cX ℓ a v < q) : gp q (drv a) (cT ℓ a v) ≠ 0 := gp_live h.chord (cT_mem h v) hq

/-! ## The density of 15.A1 -/

theorem chart_eq (h : Gd β ℓ a) (hx : cX ℓ a v < x) : contactChart ℓ a v x = im x (drv a) (cT ℓ a v) - drv a (cT ℓ a v) := by
  have hx0 := (cX_nonneg h v).trans_lt hx
  have h3 := Lib.N7_2LoewnerLim.fwdMap_real_side (s := .right) (continuous_rl (drv a)) (cT ℓ a v).coe_nonneg (alive_of_gp hx0 (gp_cT_live h hx))
  have hr := rl_drv h.chord.shore.cont
  unfold contactChart Drive.centered
  rw [← hr, h3]
  simp [Lib.N7_2LoewnerLim.sImg, im_apply, rl_coe]

theorem density_eq {k r C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) (h : Gd β ℓ a) (hx : cX ℓ a v < x) :
    ENNReal.ofReal (C * deriv (contactChart ℓ a v) x * contactChart ℓ a v x ^ (-(2 * (r + 2) / k))) =
      ENNReal.ofReal C * martE k r x (drv a) (cT ℓ a v) := by
  have hx0 := (cX_nonneg h v).trans_lt hx
  have hg := gp_cT_live h hx
  have hd : deriv (contactChart ℓ a v) x = Lib.N6_1.dflow (rl (drv a)) x (cT ℓ a v) := by
    refine HasDerivAt.deriv (((hasDerivAt_im hx0 (alive_of_gp hx0 hg)).sub_const (drv a (cT ℓ a v))).congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds hx] with y hy using chart_eq h hy
  have hc := im_contact h.chord (cT_mem h v)
  have hgp : gp x (drv a) (cT ℓ a v) = im x (drv a) (cT ℓ a v) - drv a (cT ℓ a v) := by rw [gp_apply, hc]
  have hpos : 0 < im x (drv a) (cT ℓ a v) - drv a (cT ℓ a v) := by
    rw [← hgp]; exact lt_of_le_of_ne (gp_nonneg hx0.le _ _) hg.symm
  rw [martE_eq hx0 hg, ← ENNReal.ofReal_mul hC, hd, chart_eq h hx, mart, hgp, mul_assoc C, mul_assoc _ _ (_ ^ (-(2 * r / k))), ← Real.rpow_add hpos]
  congr 4
  field_simp; ring

/-! ## Points swallowed just before `T_s` -/

theorem sw_hit (h : Gd β ℓ a) (h0 : 0 < q) (hq : q ≤ cX ℓ a s) : gp q (drv a) (sw q (drv a)) = 0 ∧ sw q (drv a) ≤ cT ℓ a s :=
  ⟨gp_sw (gp_cT_dead h h0 hq), sw_le (gp_cT_dead h h0 hq)⟩

/-- If `s` carries no gap, points near `x_s` are swallowed near `T_s`. -/
theorem sw_near (h : Gd β ℓ a) (hs : Lev.invL (ℓ a) s = Lev.invR (ℓ a) s) (ht : t < cT ℓ a s) :
    ∃ y < cX ℓ a s, ∀ q, y < q → q ≤ cX ℓ a s → t < sw q (drv a) := by
  have h1 : ℓ a t < s := by
    by_contra hn
    have h2 : Lev.invL (ℓ a) s ≤ t := csInf_le (OrderBot.bddBelow _) (not_lt.1 hn)
    rw [hs] at h2
    exact h2.not_gt ht
  obtain ⟨s', h2, h3⟩ := exists_between h1
  refine ⟨cX ℓ a s', cX_lt h h3, fun q hq hq' => (lt_cT h h2).trans_le ?_⟩
  have h0 : 0 < q := (cX_nonneg h s').trans_lt hq
  by_contra hn
  exact gp_cT_live h hq (gp_absorb h0.le (not_le.1 hn).le (sw_hit h h0 hq').1)

theorem sw_pos (h : Gd β ℓ a) (h0 : 0 < q) (hq : q ≤ cX ℓ a s) : 0 < sw q (drv a) := by
  refine lt_of_le_of_ne bot_le fun e => ?_
  have h1 := (sw_hit h h0 hq).1
  rw [← e, gp_zero (by rw [drv_eq h.chord.shore.cont]; exact h.chord.shore.zero) h0.le] at h1
  exact h0.ne' h1

end MoT.S15A22
