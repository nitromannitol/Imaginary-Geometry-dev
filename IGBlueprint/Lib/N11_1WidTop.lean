import IGBlueprint.Lib.N11_1FinTop
import IGBlueprint.Lib.N11_1WidArg
import IGBlueprint.Lib.N11_1WidClo

/-! # Node 11.1 for wider gates: the derivative argument at the top rail -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open Filter
open Topology
open Set
open Function
open Metric
open IGBlueprint.Lib.N11_1FinCov (box isOpen_box box_mono)
open IGBlueprint.Lib.N11_1FinCyc

namespace IGBlueprint.Lib.Wid.N11_1FinRail

open IGBlueprint.Lib.N11_1FinRail

variable [Tall]

variable {P P' : ℂ → ℂ} {a a' : ℂ → ℝ}

/-- The factor of the chart of the strip. -/
def kp : ℝ := Real.pi / Hh

theorem kp_pos : 0 < kp := div_pos Real.pi_pos Hh_pos

theorem kp_ne : (kp : ℂ) ≠ 0 := by exact_mod_cast kp_pos.ne'

theorem kp_Hh : kp * Hh = Real.pi := div_mul_cancel₀ _ Hh_ne

theorem kp_iH : (kp : ℂ) * iH = Real.pi * Complex.I := by
  rw [iH_eq, ← mul_assoc, ← Complex.ofReal_mul, kp_Hh]

/-- The chart of the strip. -/
def E (z : ℂ) : ℂ := Complex.exp (kp * z)

theorem E_im (z : ℂ) : (E z).im = Real.exp (kp * z.re) * Real.sin (kp * z.im) := by
  rw [E, Complex.exp_im]
  simp

theorem E_deriv (z : ℂ) : HasDerivAt E (kp * E z) z := by
  have h1 : HasDerivAt (fun z : ℂ => (kp : ℂ) * z) (kp : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (kp : ℂ)
  have := h1.cexp
  rwa [mul_comm] at this

theorem log_E {z : ℂ} (h0 : -Hh < z.im) (h1 : z.im ≤ Hh) : Complex.log (E z) = kp * z := by
  have hpi := kp_pos
  refine Complex.log_exp ?_ ?_
  · have : ((kp : ℂ) * z).im = kp * z.im := by simp
    rw [this]
    nlinarith [kp_Hh]
  · have : ((kp : ℂ) * z).im = kp * z.im := by simp
    rw [this]
    nlinarith [kp_Hh]

theorem duo_E (h : Rail P) : Duo (box J 0 Hh) E P where
  op := isOpen_box isOpen_J 0 Hh
  d z _ := (E_deriv z).differentiableAt.differentiableWithinAt
  d' := h.diff
  i z hz w hw e := by
    have e1 := log_E (z := z) (by linarith [hz.2.1, Hh_pos]) hz.2.2.le
    have e2 := log_E (z := w) (by linarith [hw.2.1, Hh_pos]) hw.2.2.le
    rw [e, e2] at e1
    exact (mul_left_cancel₀ (by exact_mod_cast kp_pos.ne') e1).symm
  i' := h.inj.mono box_tall
  u z hz := by
    rw [E_im]
    have hpi := kp_pos
    refine mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (mul_pos hpi hz.2.1) ?_)
    have h1 := mul_lt_mul_of_pos_left hz.2.2 hpi
    rwa [kp_Hh] at h1
  u' := h.up

/-- The straight path from the center. -/
def sp (p : ℂ) (t : ℝ) : ℂ := iH / 2 + t * (p - iH / 2)

theorem sp_mem {p : ℂ} (hp : p ∈ tall) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : sp p t ∈ box J 0 Hh := by
  obtain ⟨h1, h2⟩ := hp
  have e1 : (sp p t).re = t * p.re := by simp [sp]
  have e2 : (sp p t).im = Hh / 2 + t * (p.im - Hh / 2) := by simp [sp]
  have hHp := Hh_pos
  have h3 : -4 < p.re ∧ p.re < 4 := h1
  refine ⟨?_, ?_⟩
  · rw [e1]
    constructor <;> nlinarith [ht.1, ht.2, h3.1, h3.2]
  · rw [e2]
    constructor <;> nlinarith [ht.1, ht.2, h2.1, h2.2]

theorem sp_lim {p : ℂ} : Tendsto (sp p) (𝓝[<] 1) (𝓝 p) := by
  have h1 : Continuous (sp p) := by unfold sp; fun_prop
  have h2 := (h1.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  have h3 : sp p 1 = p := by simp [sp]
  rwa [h3] at h2

theorem sp_lim' {p : ℂ} (hp : p ∈ tall) : Tendsto (sp p) (𝓝[<] 1) (𝓝[box J 0 Hh] p) :=
  tendsto_nhdsWithin_iff.2 ⟨sp_lim, by
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht using sp_mem hp ht⟩

theorem sp_acc (h : Rail P) {p : ℂ} (hp : p ∈ tall) (hr : p.im = 0 ∨ p.im = Hh) :
    Acc (box J 0 Hh) E P (iH / 2) (sp p) (E p).re (P p).re where
  cont := by unfold sp; fun_prop
  base := by simp [sp]
  mem t ht := sp_mem hp ht
  lim := by
    have h1 : E p = ((E p).re : ℂ) := by
      refine Complex.ext (by simp) ?_
      rw [Complex.ofReal_im, E_im]
      rcases hr with h | h <;> simp [h, kp_Hh]
    rw [← h1]
    exact (E_deriv p).continuousAt.tendsto.comp sp_lim
  lim' := by
    have h1 : P p = ((P p).re : ℂ) := by
      refine Complex.ext (by simp) ?_
      rw [Complex.ofReal_im]
      exact h.real p hp.1 hr
    rw [← h1]
    exact ((h.cont p hp).mono box_tall).tendsto.comp (sp_lim' hp)

theorem bot_tall {x : ℝ} (hx : x ∈ J) : (x : ℂ) ∈ tall := by simpa [tall] using hx

theorem top_tall {x : ℝ} (hx : x ∈ J) : (x : ℂ) + iH ∈ tall := by simpa [tall] using hx

theorem reg_bot (h : Rail P) {x : ℝ} (hx : x ∈ J) : Reg E P (sp x) (E x).re (P x).re := by
  have hpi := kp_pos
  have h1 : E x = ((E x).re : ℂ) := by
    refine Complex.ext (by simp) ?_
    rw [Complex.ofReal_im, E_im]
    simp
  have hEx : (E x).re = Real.exp (kp * x) := by
    rw [E, ← Complex.ofReal_mul, Complex.exp_ofReal_re]
  have hl : Complex.log (E x) / kp = x := by
    rw [log_E (by simp) (by simp)]
    exact mul_div_cancel_left₀ _ kp_ne
  have hsl : E x ∈ Complex.slitPlane := by
    rw [h1, hEx]
    exact Complex.ofReal_mem_slitPlane.2 (Real.exp_pos _)
  have hra : AnalyticAt ℂ (rf P) x :=
    h.rdiff.analyticAt ((isOpen_box isOpen_J (-Hh) Hh).mem_nhds (real_box hx))
  have hld : HasDerivAt (fun w => Complex.log w / kp) ((E x)⁻¹ / kp) (E x) :=
    (Complex.hasDerivAt_log hsl).div_const _
  have hS : HasDerivAt (fun w => rf P (Complex.log w / kp))
      (deriv (rf P) x * ((E x)⁻¹ / kp)) (E x) := by
    have h2 : HasDerivAt (rf P) (deriv (rf P) x) (Complex.log (E x) / kp) := by
      rw [hl]
      exact hra.differentiableAt.hasDerivAt
    exact h2.comp (E x) hld
  refine ⟨fun w => rf P (Complex.log w / kp), (deriv (rf P) x).re * ((E x).re⁻¹ / kp),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h1]
    exact hra.comp_of_eq' ((analyticAt_clog hsl).div_const) hl
  · rw [← h1]
    simp only
    rw [hl, rf_up (by simp)]
    refine Complex.ext (by simp) ?_
    rw [Complex.ofReal_im]
    exact h.real0 x (by simpa using hx) (by simp)
  · rw [← h1, hS.deriv]
    have h3 : deriv (rf P) x = ((deriv (rf P) x).re : ℂ) :=
      Complex.ext (by simp) (by rw [Complex.ofReal_im]; exact (h.dpos hx).2)
    rw [h3, h1]
    push_cast
    simp
  · rw [hEx]
    exact mul_pos (h.dpos hx).1 (by positivity)
  · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
    filter_upwards [(isOpen_box isOpen_J 0 Hh).mem_nhds (sp_mem (bot_tall hx) ht)] with z hz
    rw [log_E (by linarith [hz.2.1, Hh_pos]) hz.2.2.le, mul_div_cancel_left₀ _ (by exact_mod_cast hpi.ne'),
      rf_up hz.2.1.le]

theorem E_top (x : ℝ) : E ((x : ℂ) + iH) = -E x := by
  rw [E, E, mul_add, kp_iH, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

theorem neg_E (z : ℂ) : -E z = E (z - iH) := by
  rw [E, E, mul_sub, kp_iH, Complex.exp_sub, Complex.exp_pi_mul_I]
  ring

theorem reg_top (h : Rail P) {x : ℝ} (hx : x ∈ J) :
    Reg E P (sp (x + iH)) (E (x + iH)).re (P (x + iH)).re := by
  have hpi := kp_pos
  have hf := h.flip
  have h1 : E x = ((E x).re : ℂ) := by
    refine Complex.ext (by simp) ?_
    rw [Complex.ofReal_im, E_im]
    simp
  have hEx : (E x).re = Real.exp (kp * x) := by
    rw [E, ← Complex.ofReal_mul, Complex.exp_ofReal_re]
  have h1' : E (x + iH) = ((E (x + iH)).re : ℂ) := by
    rw [E_top, h1]
    simp
  set w0 := E (x + iH) with hw0
  have hw1 : -w0 = E x := by rw [hw0, E_top, neg_neg]
  have hl : -(Complex.log (-w0) / kp) = ((-x : ℝ) : ℂ) := by
    rw [hw1, log_E (by simp) (by simp), mul_div_cancel_left₀ _ kp_ne]
    push_cast
    rfl
  have hsl : -w0 ∈ Complex.slitPlane := by
    rw [hw1, h1, hEx]
    exact Complex.ofReal_mem_slitPlane.2 (Real.exp_pos _)
  have hx' : -x ∈ J := neg_J.2 hx
  have hra : AnalyticAt ℂ (rf fun z => P (turn z)) ((-x : ℝ) : ℂ) :=
    hf.rdiff.analyticAt ((isOpen_box isOpen_J (-Hh) Hh).mem_nhds (real_box hx'))
  set Q := rf fun z => P (turn z) with hQ
  have hld : HasDerivAt (fun w => -(Complex.log (-w) / kp)) (-((-w0)⁻¹ * -1 / kp)) w0 :=
    (((Complex.hasDerivAt_log hsl).comp w0 (hasDerivAt_neg w0)).div_const _).neg
  have hS : HasDerivAt (fun w => Q (-(Complex.log (-w) / kp)))
      (deriv Q ((-x : ℝ) : ℂ) * -((-w0)⁻¹ * -1 / kp)) w0 := by
    have h2 : HasDerivAt Q (deriv Q ((-x : ℝ) : ℂ)) (-(Complex.log (-w0) / kp)) := by
      rw [hl]
      exact hra.differentiableAt.hasDerivAt
    exact h2.comp w0 hld
  have hturn : turn ((-x : ℝ) : ℂ) = x + iH := by
    rw [turn]
    push_cast
    ring
  refine ⟨fun w => Q (-(Complex.log (-w) / kp)),
    (deriv Q ((-x : ℝ) : ℂ)).re * ((E x).re⁻¹ / kp), ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h1']
    exact hra.comp_of_eq' (((analyticAt_clog hsl).comp_of_eq' analyticAt_id.neg rfl).div_const.neg) hl
  · rw [← h1']
    simp only
    rw [hl, hQ, rf_up (by simp), hturn]
    refine Complex.ext (by simp) ?_
    rw [Complex.ofReal_im]
    exact h.real _ (by simpa using hx) (Or.inr (by simp))
  · rw [← h1', hS.deriv]
    have h3 : deriv Q ((-x : ℝ) : ℂ) = ((deriv Q ((-x : ℝ) : ℂ)).re : ℂ) :=
      Complex.ext (by simp) (by rw [Complex.ofReal_im]; exact (hf.dpos hx').2)
    rw [h3, hw1, h1]
    push_cast
    simp
    ring_nf
  · rw [hEx]
    exact mul_pos (hf.dpos hx').1 (by positivity)
  · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
    filter_upwards [(isOpen_box isOpen_J 0 Hh).mem_nhds (sp_mem (top_tall hx) ht)] with z hz
    have e1 : (z - iH).im = z.im - Hh := by simp
    have e2 : -((kp : ℂ) * (z - iH) / kp) = turn z := by
      rw [mul_div_cancel_left₀ _ (by exact_mod_cast hpi.ne'), turn]
      ring
    rw [neg_E, log_E (by rw [e1]; linarith [hz.2.1]) (by rw [e1]; linarith [hz.2.2, Hh_pos]), e2, hQ,
      rf_up (by rw [turn_im]; linarith [hz.2.2]), turn_turn]

/-- The limit of the lift along the path to the top. -/
theorem top_path (h : Rail P) (ha : Lft P a) {x x' : ℝ} (hx : x ∈ J) (hx' : x' ∈ J) :
    Tendsto (fun t => a (sp (x' + iH) t)) (𝓝[<] 1)
      (𝓝 (if (P (x' + iH)).re < (P x).re then Real.pi else -Real.pi)) := by
  have hpi := Real.pi_pos
  have hD := duo_E h
  have hy : (P x).re ≠ (P (x' + iH)).re := fun e => by
    have h1 : P x = P (x' + iH) := Complex.ext e (by
      rw [h.real x (by simpa using hx) (Or.inl (by simp)),
        h.real (x' + iH) (by simpa using hx') (Or.inr (by simp))])
    have := congrArg Complex.im (h.inj (bot_tall hx) (top_tall hx') h1)
    simp at this
    exact Hh_ne this.symm
  have hEx : (E x).re = Real.exp (kp * x) := by
    rw [E, ← Complex.ofReal_mul, Complex.exp_ofReal_re]
  have hEx' : (E (x' + iH)).re = -Real.exp (kp * x') := by
    rw [E_top, Complex.neg_re, E, ← Complex.ofReal_mul, Complex.exp_ofReal_re]
  have hlt : (E (x' + iH)).re < (E x).re := by
    rw [hEx, hEx']
    linarith [Real.exp_pos (kp * x), Real.exp_pos (kp * x')]
  have him : ∀ z : ℂ, IsArg (kp * z.im) (deriv E z) := fun z => by
    rw [(E_deriv z).deriv]
    have h1 : IsArg 0 (kp : ℂ) := by
      refine ⟨by exact_mod_cast kp_pos.ne', ?_⟩
      rw [Complex.norm_real, Real.norm_of_nonneg kp_pos.le]
      simp
    have h2 := h1.mul (isArg_exp (kp * z))
    have h3 : ((kp : ℂ) * z).im = kp * z.im := by simp
    rwa [h3, zero_add] at h2
  obtain ⟨α, α', h1, h2, h3⟩ := wind (a := fun z => a z - kp * z.im) hD
    (sp_acc h (bot_tall hx) (Or.inl (by simp))) (sp_acc h (top_tall hx') (Or.inr (by simp)))
    (reg_bot h hx) (reg_top h hx') hlt.ne' hy
    (ha.cont.sub (continuousOn_const.mul Complex.continuous_im.continuousOn)) fun z hz => by
      rw [div_eq_mul_inv, sub_eq_add_neg]
      exact (ha.arg z hz).mul (him z).inv
  have h4 : Tendsto (fun t => (sp (x : ℂ) t).im) (𝓝[<] 1) (𝓝 0) := by
    simpa [comp_def] using (Complex.continuous_im.tendsto _).comp (sp_lim (p := x))
  have h5 : Tendsto (fun t => (sp ((x' : ℂ) + iH) t).im) (𝓝[<] 1) (𝓝 Hh) := by
    simpa [comp_def] using (Complex.continuous_im.tendsto _).comp (sp_lim (p := (x' : ℂ) + iH))
  have h6 : α = 0 := by
    have h7 := ((ha.rail x hx).comp (sp_lim' (bot_tall hx))).sub (h4.const_mul kp)
    rw [mul_zero, sub_zero] at h7
    exact tendsto_nhds_unique h1 h7
  have h8 := h2.add (h5.const_mul kp)
  simp only [sub_add_cancel, kp_Hh] at h8
  convert h8 using 2
  rw [h6, sub_zero, ite_eq_left hlt, ite_eq_right (not_lt.2 hlt.le)] at h3
  rw [h3]
  rcases lt_or_gt_of_ne hy with h9 | h9
  · rw [ite_eq_right (not_lt.2 h9.le), ite_eq_right (not_lt.2 h9.le), ite_eq_left h9]
    ring
  · rw [ite_eq_left h9, ite_eq_left h9, ite_eq_right (not_lt.2 h9.le)]
    ring

/-- **The lift has a limit at the top rail.** -/
theorem Lft.top (h : Rail P) (ha : Lft P a) {x x' : ℝ} (hx : x ∈ J) (hx' : x' ∈ J) :
    Tendsto a (𝓝[box J 0 Hh] (x' + iH))
      (𝓝 (if (P (x' + iH)).re < (P x).re then Real.pi else -Real.pi)) := by
  have hpi := Real.pi_pos
  have hf := h.flip
  set Q := rf fun z => P (turn z) with hQ
  set p : ℂ := x' + iH with hp
  have hx'' : -x' ∈ J := neg_J.2 hx'
  have hturn : turn p = ((-x' : ℝ) : ℂ) := by
    rw [turn, hp]
    push_cast
    ring
  have hO := isOpen_box isOpen_J (-Hh) Hh
  have hG : ContinuousAt (fun z => deriv Q (turn z)) p := by
    refine ContinuousAt.comp (g := deriv Q) ?_ turn_diff.continuous.continuousAt
    rw [hturn]
    exact ((hf.rdiff.deriv hO).differentiableAt (hO.mem_nhds (real_box hx''))).continuousAt
  have hGp : 0 < (deriv Q (turn p)).re ∧ (deriv Q (turn p)).im = 0 := by
    rw [hturn]
    exact hf.dpos hx''
  have hsl : deriv Q (turn p) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl hGp.1)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (hG.eventually_mem (Complex.isOpen_slitPlane.mem_nhds hsl))
  set S := box J 0 Hh ∩ ball p r with hS
  have hSc : IsPreconnected S :=
    ((convex_box (convex_Ioo _ _) 0 Hh).inter (convex_ball p r)).isPreconnected
  have hval : ∀ z ∈ box J 0 Hh, deriv P z = deriv Q (turn z) * (-1 : ℂ) := fun z hz => by
    have h1 := Rail.deriv_up (P := fun z => P (turn z)) (turn_box hz).2.1
    rw [hQ, h1, deriv_turn, turn_turn]
    ring
  have hneg : IsArg Real.pi (-1 : ℂ) := by
    refine ⟨by norm_num, ?_⟩
    rw [Complex.exp_pi_mul_I]
    simp
  have hargc : ContinuousOn (fun z => (deriv Q (turn z)).arg + Real.pi) S := by
    refine ContinuousOn.add (fun z hz => ?_) continuousOn_const
    have h1 : ContinuousAt (deriv Q) (turn z) :=
      ((hf.rdiff.deriv hO).differentiableAt (hO.mem_nhds (box_wide (turn_box hz.1)))).continuousAt
    exact (ContinuousAt.comp (g := Complex.arg) (f := fun z => deriv Q (turn z))
      (Complex.continuousAt_arg (hball hz.2))
      (ContinuousAt.comp (g := deriv Q) h1 turn_diff.continuous.continuousAt)).continuousWithinAt
  have hconst : ∀ z ∈ S, ∀ w ∈ S, a z - ((deriv Q (turn z)).arg + Real.pi) =
      a w - ((deriv Q (turn w)).arg + Real.pi) := fun z hz w hw =>
    lift_eq hSc (w := deriv P) (ha.cont.mono inter_subset_left) hargc (fun v hv => ha.arg v hv.1)
      (fun v hv => by
        rw [hval v hv.1]
        exact (isArg_arg (Complex.slitPlane_ne_zero (hball hv.2))).mul hneg) hz hw
  have hSn : S ∈ 𝓝[box J 0 Hh] p :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds p hr))
  have hlimG : Tendsto (fun z => (deriv Q (turn z)).arg + Real.pi) (𝓝 p) (𝓝 (0 + Real.pi)) := by
    have h1 := (ContinuousAt.comp (g := Complex.arg) (f := fun z => deriv Q (turn z))
      (Complex.continuousAt_arg hsl) hG).tendsto
    have h2 : (deriv Q (turn p)).arg = 0 := Complex.arg_eq_zero_iff.2 ⟨hGp.1.le, hGp.2⟩
    simp only [comp_apply, h2] at h1
    exact h1.add_const _
  have hpath := sp_lim' (top_tall hx')
  have h1 := top_path h ha hx hx'
  obtain ⟨t, ht⟩ := (hpath.eventually_mem hSn).exists
  set w := sp p t with hw
  set l := if (P p).re < (P x).re then Real.pi else -Real.pi with hl
  have h2 : a w - ((deriv Q (turn w)).arg + Real.pi) = l - (0 + Real.pi) := by
    refine tendsto_nhds_unique (tendsto_const_nhds (x := a w - ((deriv Q (turn w)).arg + Real.pi))
      (f := 𝓝[<] (1 : ℝ))) ((h1.sub ((hlimG.mono_left nhdsWithin_le_nhds).comp hpath)).congr' ?_)
    filter_upwards [hpath.eventually_mem hSn] with s hs
    exact hconst _ hs _ ht
  have h3 : Tendsto (fun z => ((deriv Q (turn z)).arg + Real.pi) + (l - (0 + Real.pi)))
      (𝓝[box J 0 Hh] p) (𝓝 (0 + Real.pi + (l - (0 + Real.pi)))) :=
    (hlimG.mono_left nhdsWithin_le_nhds).add_const _
  rw [add_sub_cancel] at h3
  refine h3.congr' ?_
  filter_upwards [hSn] with z hz
  rw [← h2, hconst w ht z hz]
  ring

end IGBlueprint.Lib.Wid.N11_1FinRail
