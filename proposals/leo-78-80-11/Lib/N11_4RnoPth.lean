import IGBlueprint.Lib.N11_4RnoInv

/-! # Node 11.4, `NearOrd`: the match at the boundary points of the window on the two paths -/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped NNReal ENNReal
open Filter
open Topology
open Set
open Metric
open Function
open InnerProductSpace
open IGBlueprint.Lib.N11_1FinAff (af)
open IGBlueprint.Lib.N11_1FinCov (box isOpen_box box_mono cells mem_cells cells_mono Gated)
open IGBlueprint.Lib.Wid.N11_1FinCov (exists_local)
open IGBlueprint.Lib.N11_1FinRail hiding E E_deriv E_im E_top Gt Gt.Fd Gt.casesOn Gt.ch Gt.diff_bd
  Gt.diff_le Gt.eq Gt.far Gt.gated Gt.maps Gt.mk Gt.rail Gt.rec Gt.recOn Lft Lft.arg Lft.casesOn
  Lft.cont Lft.le Lft.low Lft.mk Lft.mv_arg Lft.rail Lft.rec Lft.recOn Lft.top Pq_real Rail
  Rail.casesOn Rail.cf_ne Rail.cf_pos Rail.cf_real Rail.cont Rail.deriv_log Rail.diff Rail.dpos
  Rail.ds_ne Rail.far Rail.far_box Rail.far_up Rail.flip Rail.inj Rail.low_log Rail.mk Rail.mono
  Rail.mv_deriv Rail.mv_le Rail.mv_low Rail.mv_real Rail.nonneg Rail.rdiff Rail.real Rail.real0
  Rail.rec Rail.recOn Rail.rf_neg Rail.rinj Rail.rs_diff Rail.rs_q Rail.rs_real Rail.size
  Rail.top_cont Rail.top_ne Rail.up Rails Rails.bv Rails.casesOn Rails.good Rails.mk Rails.rec
  Rails.recOn Rails.top arg_pi ball_cell' ball_q ball_sub ball_wide be_harm be_le be_lim be_rail
  bot_tall box_low box_tall box_wide conj_low ct ct_inn deriv_turn duo_E edge edge_one exists_levels
  im_small inn inn_box inn_convex ka ka_pos lft_harm lift_close log_E lowBox low_closure low_tall
  mb_J mn_bounded mn_close mn_harm mn_rail mv_im mv_im_nonneg mv_le' mv_small neg_E q_box q_low qb
  rail_ne rail_ne_q real_box reg_bot reg_top rf_diff rf_im rf_norm seg_low sp sp_acc sp_lim sp_lim'
  sp_mem tall thT thT_box thT_cont thT_diff thT_norm thT_real th_box th_deriv th_diff th_eq th_norm
  th_real th_small top_path top_tall turn turn_box turn_diff turn_im turn_low turn_re turn_tall
  turn_turn turned_lim up_mem v2_bd v2_rail
open IGBlueprint.Lib.Wid.N11_1FinRail
open IGBlueprint.Lib.N11_1FinGeo hiding center_box ct_center gate_pt gate_rail gf gf_eq gf_mem gp
  gp_up mem_nearby nc_gf place_eq rect_eq withRails_eq zn
open IGBlueprint.Lib.Wid.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinDefs hiding CapDensity Finish Row Start Starts Starts.bij Starts.bij'
  Starts.casesOn Starts.cont Starts.gen Starts.map Starts.mk Starts.rec Starts.recOn Starts.wall
  Starts.word Starts.zero exists_lft finish gp_maps initial joint lf nearby_congr obs pushT slab
  slab_box
open IGBlueprint.Lib.Wid.N11_1FinDefs
open IGBlueprint.Lib.N11_1FinCyc
open IGBlueprint.Lib.Wid.N11_1FinDec (Van)

namespace IGBlueprint.Lib.Wid.N11_4Rno

open IGBlueprint.Lib.N11_4Rno

open IGBlueprint.Lib.N11_3Fin (Sg realPt_inj small_near real_cl sameReading_symm)
open IGBlueprint.Lib.Wid.N11_3Fin (heights_of)
open IGBlueprint.Lib.N11_1FinCur (cutE)
open IGBlueprint.Lib.N11_4Rdm2 (InOrder)

variable [Tall]

open IGBlueprint
open IGBlueprint.Lib.N11_1Rep hiding Bank Dec Dn Kc Keep Law Law.casesOn Law.half Law.mk Law.off
  Law.prob Law.rec Law.recOn Law.run Near Ot Read Unif agrees_refl bankMatch bankMeans bank_quiet
  char_one conf_iff const_core core_closure core_cont core_half core_zero dec_up dn_meas excluded_eq
  exists_past exists_rd f_cont f_nc inj_f into_back into_cont kc_compact keep_meas law_ae law_zero
  off_zero ot_iff ot_meas read read_cut tr tr_bij tr_spec trace_core trace_phys trace_zero whole wn
  wn_H
open IGBlueprint.Lib.Wid.N11_1Rep
open IGBlueprint.Lib.N11_1RepNear hiding Ei Qd Qd_H Qd_comp Qd_dm Qd_off Qd_open Qd_swap Wd af_row
  band_int bb beta_zb cpt_one exists_edge exists_rail fc_Wd fc_tr gate_Qd gate_miss gate_off
  gated_mono hb_box ix ix_meas lft_ext low_near mb_box measurable_vals nc_Wd offCov_lim rail_ext
  resid_lim side_on slab_J slab_cells tall_closure top_near turn_box turn_tend vals van_of
open IGBlueprint.Lib.Wid.N11_1RepNear

variable {n : ℕ} {P P' : Partition n} {N : ℕ} {B δ k R : ℝ}

variable {e e' : Curve} {i : Fin n} {m m' : ℂ → ℝ} {cL cR : ℝ}

theorem seg_box {p : ℂ} (h1 : p.re ∈ N11_1FinRail.J) (h2 : p.im = 0 ∨ p.im = Hh) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    rCenter + t * (p - rCenter) ∈ box N11_1FinRail.J 0 Hh := by
  have a1 := mem_J.1 h1
  have ha : rCenter.re = 0 ∧ rCenter.im = Hh / 2 := by constructor <;> simp [rCenter]
  have hH := Hh_pos
  refine ⟨mem_J.2 ?_, ?_⟩
  · have : (rCenter + t * (p - rCenter)).re = t * p.re := by simp [ha.1]
    rw [this, abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2.le).trans_lt a1
  · have : (rCenter + t * (p - rCenter)).im = Hh / 2 + t * (p.im - Hh / 2) := by simp [ha.2]
    rw [this]
    have := ht.1; have := ht.2
    rcases h2 with h2 | h2 <;> rw [h2] <;> constructor <;> nlinarith

namespace Tw

variable (t : Tw P P' e e' i N B δ R)

include t

/-- **The seats are accesses of the window.** -/
theorem seat_acc (A : Pk k cL cR P e i m) (A' : Pk k cL cR P' e' i m') : ∃ p : ℂ, p.re ∈ N11_1FinRail.J ∧ p.im = 0 ∧
    ∃ γ, Acc (Ob P e i R) A.M A'.M (gf P i rCenter) γ (A.Pt p).re (A'.Pt p).re := by
  obtain ⟨p, a1, a2, ⟨R₁, a3, a4⟩, V, b1, b2, b3, b4, b5⟩ := t.seat 0 (Or.inl rfl)
  refine ⟨p, a1, a2, ?_⟩
  have hpt := rail_tall a1 (Or.inl a2)
  -- the level near the seat
  obtain ⟨g, hg, hg0⟩ : ∃ g : ℂ, P.place i p = pt g ∧ g ≠ 0 := by
    have h1 : P.place i p ≠ pole := fun hc => a4.1 (Or.inl hc)
    refine ⟨value (P.place i p), (pt_value h1).symm, fun h0 => a4.2 (Or.inl ?_)⟩
    rw [← pt_value h1, h0]
  have hgl : |Real.log ‖g‖ - Real.log ‖gf P i rCenter‖| < R := by
    rw [hg, mem_band hg0] at a4; exact a4.trans_lt a3
  have hgt : Tendsto (gf P i) (𝓝[box N11_1FinRail.J 0 Hh] p) (𝓝 g) := by
    have h1 := (place_cont t.v i hpt).tendsto
    rw [hg] at h1
    exact (N4_5.continuousAt_value (OnePoint.coe_ne_infty g)).tendsto.comp h1
  have hev := hgt.eventually ((lvl_cont hg0).eventually (gt_mem_nhds hgl))
  obtain ⟨ρ, hρ, hb⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hbO : gf P i '' (ball p ρ ∩ box N11_1FinRail.J 0 Hh) ⊆ Ob P e i R := by
    have hcx : IsPreconnected (gf P i '' (ball p ρ ∩ box N11_1FinRail.J 0 Hh)) :=
      ((convex_ball _ _).inter (convex_box (convex_Ioo _ _) 0 Hh)).isPreconnected.image _ ((gf_diff t.v i).continuousOn.mono inter_subset_right)
    have hsub : gf P i '' (ball p ρ ∩ box N11_1FinRail.J 0 Hh) ⊆ Ub P e i R := by
      rintro _ ⟨z, hz, rfl⟩; exact ⟨A.Q_Qd ((A.gt t.v).maps hz.2), hb hz⟩
    have hVU : gf P i '' V ⊆ Ub P e i R := by
      rintro _ ⟨w, hw, rfl⟩; exact ⟨A.Q_Qd ((A.gt t.v).maps (b1 hw)), b5 w hw⟩
    have hVO : gf P i '' V ⊆ Ob P e i R :=
      (b2.image _ ((gf_diff t.v i).continuousOn.mono b1)).subset_connectedComponentIn ⟨_, b3, rfl⟩ hVU
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 b4 _ isOpen_ball (mem_ball_self hρ)
    have h1 := hVO (mem_image_of_mem _ hz2)
    unfold Ob at h1 ⊢
    rw [connectedComponentIn_eq h1]
    exact hcx.subset_connectedComponentIn (mem_image_of_mem _ ⟨hz1, b1 hz2⟩) hsub
  -- the segment
  set c : ℝ → ℂ := fun s => rCenter + (s : ℂ) * (p - rCenter) with hc
  have hcl : Tendsto c (𝓝[<] 1) (𝓝 p) := N11_3Fin.seg_tend _ _
  obtain ⟨s₀, hs₀, hs₁⟩ : ∃ s₀ ∈ Ico (0 : ℝ) 1, ∀ s ∈ Ico s₀ 1, c s ∈ ball p ρ := by
    have h1 := hcl.eventually (ball_mem_nhds p hρ)
    obtain ⟨u, hu, hu'⟩ := (mem_nhdsLT_iff_exists_Ico_subset (a := (1 : ℝ))).1 h1
    exact ⟨max u 0, ⟨le_max_right _ _, max_lt hu zero_lt_one⟩, fun s hs => hu' ⟨(le_max_left _ _).trans hs.1, hs.2⟩⟩
  set d : ℝ → ℝ := fun u => s₀ + u * (1 - s₀) with hd
  have hdm : ∀ u ∈ Ico (0 : ℝ) 1, d u ∈ Ico s₀ 1 := fun u hu => by
    have h1 := hu.1; have h2 := hu.2; have h3 := hs₀.2
    constructor <;> simp only [hd] <;> nlinarith
  have hbx : ∀ u ∈ Ico (0 : ℝ) 1, c (d u) ∈ ball p ρ ∩ box N11_1FinRail.J 0 Hh := fun u hu =>
    ⟨hs₁ _ (hdm u hu), seg_box a1 (Or.inl a2) ⟨hs₀.1.trans (hdm u hu).1, (hdm u hu).2⟩⟩
  have hev1 : ∀ᶠ u : ℝ in 𝓝[<] 1, u ∈ Ico (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one (α := ℝ)))] with u hu hu'
    exact ⟨le_of_lt hu', hu⟩
  have hdl : Tendsto d (𝓝[<] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hev1.mono fun u hu => (hdm u hu).2⟩
    have : ContinuousAt d 1 := by simp only [hd]; fun_prop
    have h := this.tendsto
    simp only [hd] at h
    rw [show s₀ + 1 * (1 - s₀) = 1 by ring] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hlim : ∀ {W : ℂ → ℂ}, Rail W → Tendsto (fun u => W (c (d u))) (𝓝[<] 1) (𝓝 (((W p).re : ℝ) : ℂ)) := fun {W} hW => by
    have e1 : (((W p).re : ℝ) : ℂ) = W p := Complex.ext (by simp) (by rw [Complex.ofReal_im, hW.real p a1 (Or.inl a2)])
    rw [e1]
    exact ((hW.cont p hpt).mono box_tall).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hcl.comp hdl, hev1.mono fun u hu => (hbx u hu).2⟩)
  have hw : gf P i rCenter ∈ Ob P e i R := mem_connectedComponentIn (t.ctr_mem A)
  have hj : JoinedIn (Ob P e i R) (gf P i rCenter) (gf P i (c (d 0))) := by
    have h1 := (t.ob_open.isConnected_iff_isPathConnected).1 ⟨⟨_, hw⟩, isPreconnected_connectedComponentIn⟩
    exact h1.joinedIn _ hw _ (hbO (mem_image_of_mem _ (hbx 0 ⟨le_rfl, zero_lt_one⟩)))
  refine N11_3Fin.acc_pre hj (γ := fun u => gf P i (c (d u))) ⟨?_, rfl, fun u hu => hbO (mem_image_of_mem _ (hbx u hu)), ?_, ?_⟩
  · exact (gf_diff t.v i).continuousOn.comp (f := fun u => c (d u)) (by simp only [hc, hd]; fun_prop) fun u hu => (hbx u hu).2
  · exact (hlim A.rail).congr' (hev1.mono fun u hu => (A.gt t.v).eq _ (hbx u hu).2)
  · refine (hlim A'.rail).congr' (hev1.mono fun u hu => ?_)
    show _ = A'.M (gf P i (c (d u)))
    rw [gf_congr t.pl i (hbx u hu).2]
    exact (A'.gt t.v').eq _ (hbx u hu).2

/-- **The match at a boundary point on the two paths.** -/
theorem path_case (A : Pk k cL cR P e i m) (A' : Pk k cL cR P' e' i m') {p : ℂ} (hl : |Real.log ‖p‖ - Real.log ‖gf P i rCenter‖| < R)
    (hp0 : p ≠ 0) (hp : p ∈ dm P.d) (hp' : p ∈ dm P'.d)
    {𝒰 : Ultrafilter ℂ} (h𝒰 : (𝒰 : Filter ℂ) ≤ 𝓝[Ob P e i R] p) {x y : ℝ} (hx : Tendsto A.M 𝒰 (𝓝 (x : ℂ))) (hy : Tendsto A'.M 𝒰 (𝓝 (y : ℂ)))
    (h1 : x ∉ A.Bad) (h2 : y ∉ A'.Bad) : (x ∈ A.L ∧ y ∈ A'.L) ∨ (x ∈ A.R ∧ y ∈ A'.R) := by
  have hO : ∀ᶠ z in (𝒰 : Filter ℂ), z ∈ Ob P e i R := h𝒰 self_mem_nhdsWithin
  have hm : ∀ᶠ z in (𝒰 : Filter ℂ), z ∈ A.Q := hO.mono fun z hz => t.ob_Q A hz
  have hm' : ∀ᶠ z in (𝒰 : Filter ℂ), z ∈ A'.Q := hO.mono fun z hz => t.ob_Q' A' hz
  have hG := A.at_path t.v (h𝒰.trans nhdsWithin_le_nhds) hm hx hp
  have hG' := A'.at_path t.v' (h𝒰.trans nhdsWithin_le_nhds) hm' hy hp'
  have hs := A.rm.on_path h1 (show 0 < (nc P.d p).im from nc_mem hp) hG
  have hs' := A'.rm.on_path h2 (show 0 < (nc P'.d p).im from nc_mem hp') hG'
  have hZl : ∀ {x₁ : ℝ} {g : ℂ}, g ∈ H → A.G x₁ = pt g → Tendsto A.Zf (𝓝[H] (x₁ : ℂ)) (𝓝 (fc P.d g)) := fun {x₁ g} hg e1 =>
    A.Zf_lim t.v (subset_closure (mem_image_of_mem _ hg)) e1 (fc_pt t.v.1 hg).1
  obtain ⟨r, hr, hrb'⟩ := t.half_ball A le_rfl hl hp0 h𝒰 hx (by have h3 := hZl (nc_mem hp) hG; rwa [fc_nc hp] at h3)
  have hrb : ∀ ζ ∈ ball (x : ℂ) r ∩ H, A.Zf ζ ∈ Ob P e i R := fun ζ hζ => (hrb' ζ hζ).1
  have hS : ∀ x₁ : ℝ, x₁ ∉ {u | u ∈ A.Bad ∨ ¬ 0 < (A.a.η (A.θ u)).im} → x₁ ∉ A.Bad ∧ 0 < (A.a.η (A.θ x₁)).im := fun x₁ hx₁ =>
    ⟨fun h => hx₁ (Or.inl h), by by_contra h; exact hx₁ (Or.inr h)⟩
  have hfill : ball (x : ℂ) r ∩ H ⊆ (A.Y ∘ nc P.d) '' Ob P e i R := fun ζ hζ => ⟨A.Zf ζ, hrb ζ hζ, A.M_Zf t.v hζ.2⟩
  have hinv : ∀ ζ ∈ ball (x : ℂ) r ∩ H, invFunOn (A.Y ∘ nc P.d) (Ob P e i R) ζ = A.Zf ζ := fun ζ hζ => by
    have h3 := invFunOn_mem (hfill hζ)
    have h4 := invFunOn_eq (hfill hζ)
    exact (A.Q_cht t.v).inj (t.ob_Q A h3) (A.Zf_Q hζ.2) (h4.trans (A.M_Zf t.v hζ.2).symm)
  -- the partners
  obtain ⟨u, hu⟩ := t.ar
  have hpole : pole ∈ closure half := N4_5.pole_mem_closure_half
  have hη' : ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ A'.T → pt (A'.a.η s) ∈ closure half := fun s hs =>
    A'.cl ((N11_1Rep.pt_mem_cut A'.fine A'.le _).2 ⟨s, hs, rfl⟩)
  have hpart : ∀ x₁ : ℝ, x₁ ∉ {u | u ∈ A.Bad ∨ ¬ 0 < (A.a.η (A.θ u)).im} ∧ x₁ ∈ A.L ∪ A.R ∧ |x₁ - x| < r → ∃ s' : ℝ≥0, (s' : ℝ≥0∞) ≤ A'.T ∧ A'.a.η s' ∈ H ∧
      P'.d.f (pt (A'.a.η s')) = P.d.f (pt (A.a.η (A.θ x₁))) ∧
      (A'.κ s' = u ⟨A.κ (A.θ x₁), A.vis.mem _⟩ ∨ (s' : ℝ≥0∞) = A'.T ∧ A'.κ s' ≤ u ⟨A.κ (A.θ x₁), A.vis.mem _⟩) := fun x₁ ⟨b1, b2, b3⟩ => by
    obtain ⟨b1, c4⟩ := hS x₁ b1
    obtain ⟨-, c2, c3, -⟩ := A.rm.strand x₁ b1 b2
    refine exists_partner t.v'.1 t.ag.1 A.vis A'.vis hη' hpole hu c2.le rfl c4 ?_
    rw [(fc_pt t.v.1 c4).1, mem_Zi t.v (ne_of_H (fc_pt t.v.1 c4).2)]
    have : (𝓝[H] (x₁ : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot x₁
    refine le_of_tendsto ((lvl_cont (ne_of_H (fc_pt t.v.1 c4).2)).tendsto.comp (hZl c4 c3)) ?_
    have hx₁ : (x₁ : ℂ) ∈ ball (x : ℂ) r := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]; exact b3
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hx₁), self_mem_nhdsWithin] with ζ c5 c6
    exact (ob_ub (hrb ζ ⟨c5, c6⟩)).2.le
  choose! σ hσ1 hσ2 hσ3 hσ4 using hpart
  obtain ⟨p₀, r1, r2, γ, hγ⟩ := t.seat_acc A A'
  have T : Tie (Ob P e i R) (nc P.d) (nc P'.d) A.Y A'.Y A'.S A'.a A'.T {u | u ∈ A.Bad ∨ ¬ 0 < (A.a.η (A.θ u)).im} A.θ A.L A.R A'.Bad A'.L A'.R x r σ (gf P i rCenter) γ
      (A.Pt p₀).re (A'.Pt p₀).re := by
    refine ⟨t.duo A A', isPreconnected_connectedComponentIn, mem_connectedComponentIn (t.ctr_mem A), hγ,
      (t.sides A A' r1 (Or.inl r2)).imp (fun h => ⟨fun x _ hx => h.1 x hx, fun y _ hy => h.2 y hy⟩) (fun h => ⟨fun x _ hx => h.1 x hx, fun y _ hy => h.2 y hy⟩),
      fun z hz => A'.nc_S t.v' (t.ob_Q' A' hz), (nc_cht t.v'.1).diff.continuousOn.mono ((t.ob_Q' A').trans A'.Q_dm),
      fun s hs => A'.path_off hs, hr, hfill, fun x₁ b1 b2 b3 => ?_, fun x₁ b1 b2 b3 y₁ c1 c2 c3 hlt => ?_⟩
    · refine ⟨hσ1 x₁ ⟨b1, b2, b3⟩, hσ2 x₁ ⟨b1, b2, b3⟩, ?_⟩
      obtain ⟨b1', c4⟩ := hS x₁ b1
      obtain ⟨-, -, c3, -⟩ := A.rm.strand x₁ b1' b2
      have d1 := hσ2 x₁ ⟨b1, b2, b3⟩
      have d2 := hσ3 x₁ ⟨b1, b2, b3⟩
      rw [(fc_pt t.v'.1 d1).1, (fc_pt t.v.1 c4).1] at d2
      have d3 : ContinuousAt (nc P'.d) (fc P.d (A.a.η (A.θ x₁))) := by
        rw [← pt_inj d2]
        exact ((nc_cht t.v'.1).diff.differentiableAt ((dm_open t.v'.1).mem_nhds (mem_image_of_mem _ d1))).continuousAt
      have d4 := d3.tendsto.comp (hZl c4 c3)
      rw [← pt_inj d2, nc_fc t.v'.1 d1] at d4
      refine d4.congr' ?_
      have hx₁ : (x₁ : ℂ) ∈ ball (x : ℂ) r := by
        rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]; exact b3
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hx₁), self_mem_nhdsWithin] with ζ c5 c6
      rw [hinv ζ ⟨c5, c6⟩]; rfl
    · obtain ⟨b1', d4⟩ := hS x₁ b1
      obtain ⟨c1', d4'⟩ := hS y₁ c1
      obtain ⟨-, d2, -, -⟩ := A.rm.strand x₁ b1' b2
      obtain ⟨-, d2', -, -⟩ := A.rm.strand y₁ c1' c2
      refine partner_order A.vis A'.vis d2.le d2'.le (hσ1 x₁ ⟨b1, b2, b3⟩) (hσ1 y₁ ⟨c1, c2, c3⟩) (hσ4 x₁ ⟨b1, b2, b3⟩) (hσ4 y₁ ⟨c1, c2, c3⟩)
        (hσ3 x₁ ⟨b1, b2, b3⟩) (hσ3 y₁ ⟨c1, c2, c3⟩) (fun e => hlt.ne ?_) hlt
      exact A.fine.simple.1 (show _ < A.a.life from d2.trans_le A.le) (show _ < A.a.life from d2'.trans_le A.le) (inj_f t.v d4 d4' e)
  have h00 : |x - x| < r := by simpa using hr
  have hxE : x ∉ {u | u ∈ A.Bad ∨ ¬ 0 < (A.a.η (A.θ u)).im} := fun h => h.elim h1 fun h => h (by
    obtain ⟨-, -, c3, -⟩ := A.rm.strand x h1 hs
    rw [← pt_inj (hG.symm.trans c3)]; exact nc_mem hp)
  obtain ⟨y₁, k1, -⟩ := T.lim A'.fine A'.le A'.rm A'.S_open h00 hxE hs
  have k2 : Tendsto A.M 𝒰 (𝓝[H] (x : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨hx, hm.mono fun z hz => (A.Q_cht t.v).up z hz⟩
  have k3 : y₁ = realPt y := by
    refine tendsto_nhds_unique (k1.comp k2) (Tendsto.congr' ?_ (pt_open.continuous.continuousAt.tendsto.comp hy))
    filter_upwards [hm, hx.eventually (ball_mem_nhds _ hr)] with z hz hz'
    show pt (A'.M z) = pt (A'.Y (nc P'.d (invFunOn (A.Y ∘ nc P.d) (Ob P e i R) (A.M z))))
    rw [hinv _ ⟨hz', (A.Q_cht t.v).up z hz⟩, A.Zf_M t.v hz]; rfl
  subst k3
  refine T.keep A'.fine A'.le A'.rm A'.S_open A.rm (fun u hu => (hS u hu).1) (fun u v h3 h4 => ?_) hxE hs h2 k1
  obtain ⟨z, h5, h6, h7⟩ := A.rm.dens u v h3 h4
  exact ⟨z, h5, fun h => h.elim h6 fun h => h h7⟩

end Tw

end IGBlueprint.Lib.Wid.N11_4Rno
