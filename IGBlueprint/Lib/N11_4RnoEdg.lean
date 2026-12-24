import IGBlueprint.Lib.N11_1RepNearPnt
import IGBlueprint.Lib.N11_1WidRNearPnt
import IGBlueprint.Lib.N11_1WidRNearHts
import IGBlueprint.Lib.N11_1WidRNearVan

/-! # Node 11.4, `NearOrd`: each rail of a gate has a point in the window which is seen from the center

The proof of `N11_1WidRNearPnt.exists_rail` with a component of the band in place of the half disc. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory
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
open IGBlueprint.Lib.N11_1FinGeo (value_pt pt_value pt_inj dm dm_H)

namespace IGBlueprint.Lib.Wid.N11_4Rno

open IGBlueprint.Lib.Wid.N11_1RepNear
open IGBlueprint.Lib.Wid.N11_1FinGeo

open IGBlueprint.Lib.N11_1RepNear

variable [Tall]

open IGBlueprint

variable {l R : ℝ} {F : ℂ → ℂ} {𝒰 : Filter ℂ}

/-- **A rail point with a bounded level**, seen from `i/8` in the band. -/
theorem exists_rail_in (M : ℝ) : ∃ R₁ : ℝ, 0 < R₁ ∧ M < R₁ ∧ ∀ (F : ℂ → ℂ) (G : ℂ → Sph) (l : ℝ),
    DifferentiableOn ℂ F (box J 0 Hh) → MapsTo F (box J 0 Hh) H → (∀ z ∈ box J 0 Hh, G z = pt (F z)) →
    (∀ x : ℝ, |x| ≤ 1 / 2 → ContinuousWithinAt G (box J 0 Hh) (x : ℂ)) →
    |lv l (F ((0 : ℝ) + (1 / 8 : ℝ) * Complex.I))| ≤ M → 
      ∃ x : ℝ, |x| ≤ 1 / 2 ∧ (x : ℂ) ∈ closure (connectedComponentIn (hb 0 (1 / 2) ∩ {z | |lv l (F z)| < R₁}) ((0 : ℝ) + (1 / 8 : ℝ) * Complex.I)) ∧
        G (x : ℂ) ∈ band l R₁ := by
  obtain ⟨R₀, hR₀, hbig⟩ := cosh_big (4 * Real.cosh (M / 2))
  set R₁ := max R₀ (M + 1) with hR₁d
  have hR₁ : 0 < R₁ := hR₀.trans_le (le_max_left _ _)
  refine ⟨R₁, hR₁, (by linarith : M < M + 1).trans_le (le_max_right _ _), fun F G l hFd hFm hGF hGc hl => ?_⟩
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
  set z₀ : ℂ := ((0 : ℝ) : ℂ) + ((1 / 8 : ℝ) : ℂ) * Complex.I with hz₀
  have hz0 : z₀ ∈ hb 0 (1 / 2) := by
    refine ⟨?_, by simp [hz₀]⟩
    rw [mem_ball, dist_eq_norm, hz₀, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    norm_num
  set U : Set ℂ := hb 0 (1 / 2) ∩ {z | |lv l (F z)| < R₁} with hUd
  have hUo : IsOpen U := isOpen_iff_mem_nhds.2 fun z hz => inter_mem ((isOpen_hb 0 (1 / 2)).mem_nhds hz.1) (by
    have h1 : F z ≠ 0 := fun e => by
      have h2 : (0 : ℝ) < (F z).im := hFm (hb_box hz.1)
      rw [e] at h2; exact lt_irrefl _ h2
    have h2 : ContinuousAt (fun w => |lv l (F w)|) z :=
      ((((hFa z (hb_box hz.1)).continuousAt.norm).log (norm_ne_zero_iff.2 h1)).sub continuousAt_const).abs
    exact h2.eventually (gt_mem_nhds hz.2))
  set V := connectedComponentIn U z₀ with hV
  have hVo : IsOpen V := hUo.connectedComponentIn
  have hVb : V ⊆ hb 0 (1 / 2) := (connectedComponentIn_subset _ _).trans inter_subset_left
  have hz0V : z₀ ∈ V := mem_connectedComponentIn ⟨hz0, by
    refine lt_of_le_of_lt hl ?_
    exact (by linarith : M < M + 1).trans_le (le_max_right _ _)⟩
  have key := harm_max (O := V) (w := fun z => c * (1 - Sm 0 (1 / 2) z) - (majF l (F z)).re)
    hVo (isBounded_ball.subset (hVb.trans inter_subset_left)) (fun z hz => ?_) (fun p hp ε hε => ?_)
    z₀ hz0V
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
    have h4 := hbig R₁ (le_max_left _ _)
    have h5 := Real.cosh_pos (M / 2)
    have h6 : c * (1 / 2) ≤ c * (1 - Sm 0 (1 / 2) ((0 : ℝ) + (1 / 8 : ℝ) * Complex.I)) := by
      refine mul_le_mul_of_nonneg_left ?_ hc0
      norm_num at h1 ⊢
      linarith
    have h7 : Real.cosh (M / 2) < c * (1 / 2) := by
      rw [hc]
      nlinarith [Real.cosh_pos (R₁ / 2)]
    linarith
  · replace hz := hVb hz
    exact (((harmonicAt_const (1 : ℝ)).sub (Sm_harm (by norm_num) hz.2)).const_smul (c := c)).sub
      (N4_1.harmonicAt_comp (m := fun z => (majF l z).re) (majF_harm l _ (hFm (hb_box hz))) (hFa z (hb_box hz)))
  · have hpV : p ∉ V := fun h => by
      have := hp.2
      rw [hVo.interior_eq] at this
      exact this h
    by_cases hph : p ∈ hb 0 (1 / 2)
    · have h1 : R₁ ≤ |lv l (F p)| := by
        by_contra hcon'
        have hpU : p ∈ U := ⟨hph, not_le.1 hcon'⟩
        obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hp.1 _ hUo.connectedComponentIn (mem_connectedComponentIn hpU)
        refine hpV ?_
        rw [hV, connectedComponentIn_eq hz2, ← connectedComponentIn_eq hz1]
        exact mem_connectedComponentIn hpU
      have h2 := (hU p (hb_box hph)).1
      have h7 : Real.cosh (R₁ / 2) ≤ Real.cosh (lv l (F p) / 2) := by
        rw [Real.cosh_le_cosh, abs_div, abs_div, abs_of_pos hR₁]
        exact div_le_div_of_nonneg_right h1 (abs_nonneg _)
      have h8 : c ≤ √2 / 2 * Real.cosh (lv l (F p) / 2) := mul_le_mul_of_nonneg_left h7 (by positivity)
      have h9 := mul_nonneg hc0 (Sm_nonneg (x := 0) (r := 1 / 2) p)
      have h3 : ContinuousAt (fun z => c * (1 - Sm 0 (1 / 2) z) - (majF l (F z)).re) p :=
        (continuousAt_const.mul (continuousAt_const.sub (Sm_harm (by norm_num) hph.2).1.continuousAt)).sub
          (N4_1.harmonicAt_comp (m := fun z => (majF l z).re) (majF_harm l _ (hFm (hb_box hph))) (hFa p (hb_box hph))).1.continuousAt
      have h4 : c * (1 - Sm 0 (1 / 2) p) - (majF l (F p)).re < ε := by linarith
      filter_upwards [nhdsWithin_le_nhds (h3.eventually (gt_mem_nhds h4))] with z hz using hz.le
    replace hp : p ∈ closure V ∧ p ∉ hb 0 (1 / 2) := ⟨hp.1, hph⟩
    have hpc : ‖p‖ ≤ 1 / 2 := by
      have h2 : p ∈ closedBall (((0 : ℝ)) : ℂ) (1 / 2) :=
        closure_ball_subset_closedBall (closure_mono (hVb.trans inter_subset_left) hp.1)
      simpa [mem_closedBall, dist_eq_norm] using h2
    have hpi : 0 ≤ p.im := by
      have h2 : p ∈ closure {z : ℂ | 0 < z.im} := closure_mono (hVb.trans inter_subset_right) hp.1
      exact closure_minimal (s := {z : ℂ | 0 < z.im}) (t := {z : ℂ | 0 ≤ z.im})
        (fun z hz => le_of_lt (show 0 < z.im from hz)) (isClosed_le continuous_const Complex.continuous_im) h2
    rcases eq_or_lt_of_le hpi with h2 | h2
    · have hpr : p = (p.re : ℂ) := Complex.ext rfl (by simpa using h2.symm)
      have hpx : |p.re| ≤ 1 / 2 := (Complex.abs_re_le_norm p).trans hpc
      have h3 : Tendsto (fun z => pt (F z)) (𝓝[V] p) (𝓝 (G p)) := by
        have h4 := (hGc p.re hpx).tendsto
        rw [← hpr] at h4
        refine (h4.mono_left (nhdsWithin_mono _ (hVb.trans hb_box))).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz using hGF z (hb_box (hVb hz))
      have h5 := far_level (l := l) (R := R₁) (by have := hcon p.re hpx (by rw [← hpr]; exact hp.1); rwa [← hpr] at this)
        (by filter_upwards [self_mem_nhdsWithin] with z hz using hFm (hb_box (hVb hz))) h3
      filter_upwards [h5, self_mem_nhdsWithin] with z hz hzO
      have h6 := (hU z (hb_box (hVb hzO))).1
      have h7 : Real.cosh (R₁ / 2) ≤ Real.cosh (lv l (F z) / 2) := by
        rw [Real.cosh_le_cosh, abs_div, abs_div, abs_of_pos hR₁]
        exact div_le_div_of_nonneg_right hz (abs_nonneg _)
      have h8 : c ≤ √2 / 2 * Real.cosh (lv l (F z) / 2) := mul_le_mul_of_nonneg_left h7 (by positivity)
      have h9 := mul_nonneg hc0 (Sm_nonneg (x := 0) (r := 1 / 2) z)
      linarith
    · have hcirc : ‖p - ((0 : ℝ) : ℂ)‖ = 1 / 2 := by
        rw [Complex.ofReal_zero, sub_zero]
        refine le_antisymm hpc (not_lt.1 fun hlt => hp.2 ?_)
        exact ⟨by simpa [mem_ball, dist_eq_norm] using hlt, h2⟩
      have h3 : ContinuousAt (fun z => c * (1 - Sm 0 (1 / 2) z)) p :=
        continuousAt_const.mul (continuousAt_const.sub (Sm_harm (by norm_num) h2).1.continuousAt)
      have h4 : c * (1 - Sm 0 (1 / 2) p) < ε := by
        have := mul_nonneg hc0 (sub_nonneg.2 (Sm_circle (x := 0) h2 hcirc))
        linarith
      filter_upwards [nhdsWithin_le_nhds (h3.eventually (gt_mem_nhds h4)), self_mem_nhdsWithin] with z hz hzO
      have h6 := (hU z (hb_box (hVb hzO))).1
      have h7 := Real.cosh_pos (lv l (F z) / 2)
      have h8 : 0 ≤ √2 / 2 * Real.cosh (lv l (F z) / 2) := by positivity
      linarith

/-- **Each rail has a point in the window**, which is seen from the center of the gate in the band. -/
theorem exists_seats (n : ℕ) : ∃ R₁ : ℝ, 0 < R₁ ∧ ∀ (P : Partition n) (N : ℕ) (B δ : ℝ), P.valid N B δ → ∀ i : Fin n,
    ∀ t : ℝ, (t = 0 ∨ t = Hh) → ∃ p : ℂ, p.re ∈ J ∧ p.im = t ∧ P.place i p ∈ band (Real.log ‖gf P i rCenter‖) R₁ ∧
      ∃ V ⊆ box J 0 Hh, IsPreconnected V ∧ rCenter ∈ V ∧ p ∈ closure V ∧ ∀ z ∈ V, |Real.log ‖gf P i z‖ - Real.log ‖gf P i rCenter‖| < R₁ := by
  obtain ⟨M, hM, hlev⟩ := exists_levels (η := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨R₁, hR₁, hMR, hrail⟩ := exists_rail_in M
  refine ⟨R₁, hR₁, fun P N B δ h i t ht => ?_⟩
  have hbo : IsOpen (box J 0 Hh) := isOpen_box isOpen_J 0 Hh
  have hl := hlev (gf P i) (dm P.d) (gate_gt h i).gated (dm_H h.1)
  rw [ct_center] at hl
  have hx : ∀ {x : ℝ}, |x| ≤ 1 / 2 → x ∈ J := fun hx => mem_J.2 (hx.trans_lt (by norm_num))
  have hc := ct_inn (η := 1 / 8) (by norm_num)
  rw [ct_center] at hc
  have h8 : (((0 : ℝ) : ℂ) + ((1 / 8 : ℝ) : ℂ) * Complex.I) ∈ inn (1 / 8) := ⟨by simp; norm_num, by simp; linarith [one_le_Hh]⟩
  have h8' : turn (((0 : ℝ) : ℂ) + ((1 / 8 : ℝ) : ℂ) * Complex.I) ∈ inn (1 / 8) :=
    ⟨by rw [turn_re]; simp; norm_num, by rw [turn_im]; simp; linarith [one_le_Hh]⟩
  have hin : inn (1 / 8) ⊆ box J 0 Hh := inn_box (by norm_num) (by norm_num)
  have h0 : (((0 : ℝ) : ℂ) + ((1 / 8 : ℝ) : ℂ) * Complex.I) ∈ hb 0 (1 / 2) := by
    refine ⟨?_, by simp⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    norm_num
  rcases ht with rfl | rfl
  · obtain ⟨x, h1, h3, h2⟩ := hrail (gf P i) (P.place i) (Real.log ‖gf P i rCenter‖) (gf_diff h i)
      (fun z hz => dm_H h.1 (gf_mem h i hz)) (fun z hz => place_eq h i hz)
      (fun x hx' => place_cont h i (rail_tall (by simpa using hx hx') (by simp))) (hl _ h8).le
    set V := connectedComponentIn (hb 0 (1 / 2) ∩ {z | |lv (Real.log ‖gf P i rCenter‖) (gf P i z)| < R₁}) ((0 : ℝ) + (1 / 8 : ℝ) * Complex.I)
    have hVs := connectedComponentIn_subset (hb 0 (1 / 2) ∩ {z | |lv (Real.log ‖gf P i rCenter‖) (gf P i z)| < R₁}) ((0 : ℝ) + (1 / 8 : ℝ) * Complex.I)
    refine ⟨x, by simpa using hx h1, by simp, h2, V ∪ inn (1 / 8), union_subset (fun z hz => hb_box (hVs hz).1) hin, ?_, Or.inr hc,
      closure_mono subset_union_left h3, ?_⟩
    · exact IsPreconnected.union _ (mem_connectedComponentIn ⟨h0, (hl _ h8).trans hMR⟩) h8 isPreconnected_connectedComponentIn
        (inn_convex _).isPreconnected
    · rintro z (hz | hz)
      · exact (hVs hz).2
      · exact (hl z hz).trans hMR
  · have hG : ∀ x : ℝ, |x| ≤ 1 / 2 → ContinuousWithinAt (fun z => P.place i (turn z)) (box J 0 Hh) (x : ℂ) :=
      fun x hx' => by
        have h3 : ContinuousWithinAt (P.place i) (box J 0 Hh) (turn x) :=
          place_cont h i (rail_tall (by rw [turn_re]; exact neg_J.2 (by simpa using hx hx')) (by rw [turn_im]; simp))
        exact h3.tendsto.comp turn_tend
    obtain ⟨x, h1, h3, h2⟩ := hrail (fun z => gf P i (turn z)) (fun z => P.place i (turn z)) (Real.log ‖gf P i rCenter‖)
      ((gf_diff h i).comp ((differentiable_const _).sub differentiable_id).differentiableOn fun z hz => N11_1FinRail.turn_box hz)
      (fun z hz => dm_H h.1 (gf_mem h i (N11_1FinRail.turn_box hz))) (fun z hz => place_eq h i (N11_1FinRail.turn_box hz)) hG (hl _ h8').le
    set V := connectedComponentIn (hb 0 (1 / 2) ∩ {z | |lv (Real.log ‖gf P i rCenter‖) (gf P i (turn z))| < R₁}) ((0 : ℝ) + (1 / 8 : ℝ) * Complex.I)
    have hVs := connectedComponentIn_subset (hb 0 (1 / 2) ∩ {z | |lv (Real.log ‖gf P i rCenter‖) (gf P i (turn z))| < R₁}) ((0 : ℝ) + (1 / 8 : ℝ) * Complex.I)
    have htc : Continuous turn := continuous_const.sub continuous_id
    refine ⟨turn x, by rw [turn_re]; exact neg_J.2 (by simpa using hx h1), by rw [turn_im]; simp, h2, turn '' V ∪ inn (1 / 8), ?_, ?_, Or.inr hc,
      closure_mono subset_union_left (image_closure_subset_closure_image htc (mem_image_of_mem _ h3)), ?_⟩
    · refine union_subset ?_ hin
      rintro _ ⟨z, hz, rfl⟩
      exact N11_1FinRail.turn_box (hb_box (hVs hz).1)
    · exact IsPreconnected.union _ (mem_image_of_mem _ (mem_connectedComponentIn ⟨h0, (hl _ h8').trans hMR⟩)) h8'
        (isPreconnected_connectedComponentIn.image _ htc.continuousOn) (inn_convex _).isPreconnected
    · rintro z (⟨w, hw, rfl⟩ | hz)
      · exact (hVs hw).2
      · exact (hl z hz).trans hMR

end IGBlueprint.Lib.Wid.N11_4Rno
