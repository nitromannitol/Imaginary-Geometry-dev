import IGBlueprint.Lib.N11_1RepNearPnt
import IGBlueprint.Lib.N11_1WidClose
import IGBlueprint.Lib.N11_1WidGeo

/-! # Node 11.1 for wider gates, `Near`: each rail of a gate has a point with a bounded level -/

set_option autoImplicit false
noncomputable section

open Filter
open Topology
open Set
open Function
open Metric
open InnerProductSpace
open QuantumZipper (H)
open IGBlueprint.Lib.N11_1FinCov (box isOpen_box box_mono)
open IGBlueprint.Lib.N11_1FinRail hiding E E_deriv E_im E_top Gt Gt.Fd Gt.casesOn Gt.ch Gt.eq
  Gt.gated Gt.maps Gt.mk Gt.rail Gt.rec Gt.recOn Lft Lft.arg Lft.casesOn Lft.cont Lft.le Lft.low
  Lft.mk Lft.rail Lft.rec Lft.recOn Lft.top Pq_real Rail Rail.casesOn Rail.cont Rail.diff Rail.dpos
  Rail.flip Rail.inj Rail.mk Rail.mono Rail.nonneg Rail.rdiff Rail.real Rail.real0 Rail.rec
  Rail.recOn Rail.rf_neg Rail.rinj Rail.up Rails Rails.bv Rails.casesOn Rails.good Rails.mk
  Rails.rec Rails.recOn Rails.top ball_cell' ball_sub ball_wide be_lim be_rail bot_tall box_tall
  box_wide conj_low ct ct_inn deriv_turn duo_E exists_levels inn inn_box inn_convex lft_harm log_E
  lowBox low_tall mn_harm mn_rail neg_E q_box q_low rail_ne rail_ne_q real_box reg_bot reg_top
  rf_diff seg_low sp sp_acc sp_lim sp_lim' sp_mem tall top_path top_tall turn turn_box turn_diff
  turn_im turn_re turn_tall turn_turn turned_lim up_mem v2_rail
open IGBlueprint.Lib.Wid.N11_1FinRail
open IGBlueprint.Lib.N11_1FinDec hiding Van Van.casesOn Van.flip Van.grad Van.harm Van.le Van.mk
  Van.neg Van.nonneg Van.one_side Van.rail Van.rec Van.recOn Van.small hb_mb mb turn_mb
open IGBlueprint.Lib.Wid.N11_1FinDec
open IGBlueprint.Lib.N11_1FinMax
open IGBlueprint.Lib.N11_1FinGeo (value_pt pt_value pt_inj)

namespace IGBlueprint.Lib.Wid.N11_1RepNear

open IGBlueprint.Lib.N11_1RepNear

variable [Tall]

open IGBlueprint

variable {l R : ℝ} {F : ℂ → ℂ} {𝒰 : Filter ℂ}

theorem hb_box : hb 0 (1 / 2) ⊆ box J 0 Hh := fun w hw => by
  have h1 : ‖w‖ < 1 / 2 := by simpa [dist_eq_norm] using hw.1
  have h2 := (Complex.abs_re_le_norm w).trans_lt h1
  have h3 := (Complex.abs_im_le_norm w).trans_lt h1
  have h4 : 0 < w.im := hw.2
  rw [abs_lt] at h2 h3
  exact ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, h4, by linarith [h3.2, one_le_Hh]⟩

/-- **A rail point with a bounded level.** -/
theorem exists_rail (M : ℝ) : ∃ R₁ : ℝ, 0 < R₁ ∧ ∀ (F : ℂ → ℂ) (G : ℂ → Sph) (l : ℝ),
    DifferentiableOn ℂ F (box J 0 Hh) → MapsTo F (box J 0 Hh) H → (∀ z ∈ box J 0 Hh, G z = pt (F z)) →
    (∀ x : ℝ, |x| ≤ 1 / 2 → ContinuousWithinAt G (box J 0 Hh) (x : ℂ)) →
    |lv l (F ((0 : ℝ) + (1 / 8 : ℝ) * Complex.I))| ≤ M → ∃ x : ℝ, |x| ≤ 1 / 2 ∧ G (x : ℂ) ∈ band l R₁ := by
  obtain ⟨R₁, hR₁, hbig⟩ := cosh_big (4 * Real.cosh (M / 2))
  refine ⟨R₁, hR₁, fun F G l hFd hFm hGF hGc hl => ?_⟩
  by_contra hcon
  push Not at hcon
  set c := √2 / 2 * Real.cosh (R₁ / 2) with hc
  have hs2 : 1 < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hc0 : 0 ≤ c := by have := Real.cosh_pos (R₁ / 2); positivity
  have hU : ∀ z ∈ box J 0 Hh, √2 / 2 * Real.cosh (lv l (F z) / 2) ≤ (majF l (F z)).re ∧
      (majF l (F z)).re ≤ Real.cosh (lv l (F z) / 2) := fun z hz => by
    have h1 : 0 ≤ (F z).im := (show 0 < (F z).im from hFm hz).le
    obtain ⟨h2, h3⟩ := sin_bounds (arg_mem h1).1 (arg_mem h1).2
    rw [majF_re]
    have h4 := Real.cosh_pos (lv l (F z) / 2)
    constructor
    · exact mul_le_mul_of_nonneg_right h2 h4.le
    · exact mul_le_of_le_one_left h4.le h3
  have hFa : ∀ z ∈ box J 0 Hh, AnalyticAt ℂ F z := fun z hz =>
    hFd.analyticAt ((isOpen_box isOpen_J 0 Hh).mem_nhds hz)
  have key := harm_max (O := hb 0 (1 / 2)) (w := fun z => c * (1 - Sm 0 (1 / 2) z) - (majF l (F z)).re)
    (isOpen_hb 0 (1 / 2)) (isBounded_ball.subset inter_subset_left) (fun z hz => ?_) (fun p hp ε hε => ?_)
    ((0 : ℝ) + (1 / 8 : ℝ) * Complex.I) ?_
  · have hz : (((0 : ℝ) : ℂ) + ((1 / 8 : ℝ) : ℂ) * Complex.I) ∈ box J 0 Hh :=
      ⟨by simp [mem_J], by
        have := one_le_Hh
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
          Complex.ofReal_re, mem_Ioo]
        constructor <;> linarith⟩
    have h1 := Sm_mid (x := 0) (r := 1 / 2) (y := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
    have h2 := (hU _ hz).2
    have h3 : Real.cosh (lv l (F ((0 : ℝ) + (1 / 8 : ℝ) * Complex.I)) / 2) ≤ Real.cosh (M / 2) := by
      rw [Real.cosh_le_cosh, abs_div, abs_div]
      exact div_le_div_of_nonneg_right (hl.trans (le_abs_self _)) (abs_nonneg _)
    have h4 := hbig R₁ le_rfl
    have h5 := Real.cosh_pos (M / 2)
    have h6 : c * (1 / 2) ≤ c * (1 - Sm 0 (1 / 2) ((0 : ℝ) + (1 / 8 : ℝ) * Complex.I)) := by
      refine mul_le_mul_of_nonneg_left ?_ hc0
      norm_num at h1 ⊢
      linarith
    have h7 : Real.cosh (M / 2) < c * (1 / 2) := by
      rw [hc]
      nlinarith [Real.cosh_pos (R₁ / 2)]
    linarith
  · exact (((harmonicAt_const (1 : ℝ)).sub (Sm_harm (by norm_num) hz.2)).const_smul (c := c)).sub
      (N4_1.harmonicAt_comp (m := fun z => (majF l z).re) (majF_harm l _ (hFm (hb_box hz))) (hFa z (hb_box hz)))
  · have hpc : ‖p‖ ≤ 1 / 2 := by
      have h2 : p ∈ closedBall (((0 : ℝ)) : ℂ) (1 / 2) :=
        closure_ball_subset_closedBall (closure_mono inter_subset_left hp.1)
      simpa [mem_closedBall, dist_eq_norm] using h2
    have hpi : 0 ≤ p.im := by
      have h2 : p ∈ closure {z : ℂ | 0 < z.im} := closure_mono inter_subset_right hp.1
      exact closure_minimal (s := {z : ℂ | 0 < z.im}) (t := {z : ℂ | 0 ≤ z.im})
        (fun z hz => le_of_lt (show 0 < z.im from hz)) (isClosed_le continuous_const Complex.continuous_im) h2
    rcases eq_or_lt_of_le hpi with h2 | h2
    · have hpr : p = (p.re : ℂ) := Complex.ext rfl (by simpa using h2.symm)
      have hpx : |p.re| ≤ 1 / 2 := (Complex.abs_re_le_norm p).trans hpc
      have h3 : Tendsto (fun z => pt (F z)) (𝓝[hb 0 (1 / 2)] p) (𝓝 (G p)) := by
        have h4 := (hGc p.re hpx).tendsto
        rw [← hpr] at h4
        refine (h4.mono_left (nhdsWithin_mono _ hb_box)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz using hGF z (hb_box hz)
      have h5 := far_level (l := l) (R := R₁) (by have := hcon p.re hpx; rwa [← hpr] at this)
        (by filter_upwards [self_mem_nhdsWithin] with z hz using hFm (hb_box hz)) h3
      filter_upwards [h5, self_mem_nhdsWithin] with z hz hzO
      have h6 := (hU z (hb_box hzO)).1
      have h7 : Real.cosh (R₁ / 2) ≤ Real.cosh (lv l (F z) / 2) := by
        rw [Real.cosh_le_cosh, abs_div, abs_div, abs_of_pos hR₁]
        exact div_le_div_of_nonneg_right hz (abs_nonneg _)
      have h8 : c ≤ √2 / 2 * Real.cosh (lv l (F z) / 2) := mul_le_mul_of_nonneg_left h7 (by positivity)
      have h9 := mul_nonneg hc0 (Sm_nonneg (x := 0) (r := 1 / 2) z)
      linarith
    · have hcirc : ‖p - ((0 : ℝ) : ℂ)‖ = 1 / 2 := by
        rw [Complex.ofReal_zero, sub_zero]
        refine le_antisymm hpc (not_lt.1 fun hlt => hp.2 ?_)
        rw [(isOpen_hb 0 (1 / 2)).interior_eq]
        exact ⟨by simpa [mem_ball, dist_eq_norm] using hlt, h2⟩
      have h3 : ContinuousAt (fun z => c * (1 - Sm 0 (1 / 2) z)) p :=
        continuousAt_const.mul (continuousAt_const.sub (Sm_harm (by norm_num) h2).1.continuousAt)
      have h4 : c * (1 - Sm 0 (1 / 2) p) < ε := by
        have := mul_nonneg hc0 (sub_nonneg.2 (Sm_circle (x := 0) h2 hcirc))
        linarith
      filter_upwards [nhdsWithin_le_nhds (h3.eventually (gt_mem_nhds h4)), self_mem_nhdsWithin] with z hz hzO
      have h6 := (hU z (hb_box hzO)).1
      have h7 := Real.cosh_pos (lv l (F z) / 2)
      have h8 : 0 ≤ √2 / 2 * Real.cosh (lv l (F z) / 2) := by positivity
      linarith
  · refine ⟨?_, by simp⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    norm_num

end IGBlueprint.Lib.Wid.N11_1RepNear
