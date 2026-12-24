import IGBlueprint.Lib.N11_4RnrCls
import IGBlueprint.Lib.N11_1WidRNear

/-! # Node 11.4, the middle of a walk: the field part of `SeenNear`

Off the records the two chords show the same piece of the band of radius `R` at every gate, and the means in the gates differ by at most `η`: then the laws
in the gates have affinity `≥ 1 - ε`. The proof of `cls_piece`, for laws after a record. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open Filter
open Topology
open Set
open Metric
open Function
open InnerProductSpace
open IGBlueprint.Lib.N11_1FinAff (af)
open IGBlueprint.Lib.N11_1FinCov (box isOpen_box box_mono cells mem_cells cells_mono Gated)
open IGBlueprint.Lib.Wid.N11_1FinCov (local_piece pc)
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

namespace IGBlueprint.Lib.Wid.N11_4Sdm

open IGBlueprint.Lib.N11_3Fin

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


/-- **Close means and the same pieces at the gates give close laws in the gates.** -/
theorem fld_near (k δ B : ℝ) (n N : ℕ) (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) : ∃ η R₀ : ℝ, 0 < η ∧ 0 < R₀ ∧
    ∀ (R : ℝ) (P P' : Partition n) (e e' : Curve) (K K' : Measure HField) (m m' : ℂ → ℝ), R₀ ≤ R → P.valid N B δ → P'.valid N B δ →
      (∀ i, EqOn (P.place i) (P'.place i) withRails) → Law k P e K m → Law k P' e' K' m' →
      (∀ i, pc (Qd P e) R (gf P i rCenter) = pc (Qd P' e') R (gf P i rCenter)) → (∀ i, Van η fun z => Ei k P m i z - Ei k P' m' i z) →
      1 - ε ≤ af (K.map (obs k P)) (K'.map (obs k P')) := by
  obtain ⟨c, hc, haf⟩ := exists_af n
  obtain ⟨R₁, hR₁, hloc⟩ := local_piece n (ε := ε) hδ hε
  set η := min 1 (ε / (c + 1)) with hη
  have hη0 : 0 < η := by positivity
  refine ⟨η, R₁, hη0, hR₁, fun R P P' e e' K K' m m' hR h h' hpl hL hL' hp hv => ?_⟩
  have hVo : IsOpen (Qd P e ∩ Qd P' e') := (Qd_open h e).inter (Qd_open h' e')
  have hVg : ∀ {a : ℝ}, a ≤ 4 → rw' P '' box (cells n a) 0 Hh ⊆ Qd P e ∩ Qd P' e' := fun ha =>
    subset_inter (row_Qd h hL ha) (by rw [row_image hpl ha]; exact row_Qd h' hL' ha)
  have hmon : ∀ {D : Set ℂ} {q : ℂ}, pc D R₁ q ⊆ pc D R q := fun {D q} =>
    connectedComponentIn_mono _ fun z hz => ⟨hz.1, lt_of_lt_of_le hz.2 hR⟩
  have hin : ∀ {D : Set ℂ} {q : ℂ}, pc D R q ⊆ D := fun {D q} z hz => (connectedComponentIn_subset _ _ hz).1
  have t1 : TrB P (Qd P e) (Qd P e ∩ Qd P' e') ε := by
    refine hloc (rw' P) (Qd P e) _ (row_gated h (Qd_dm e) fun i z hz => gate_Qd h hL.off i hz) (Qd_open h e)
      (Qd_H h e) hVo inter_subset_left (hVg (by norm_num)) (rw'_size h) fun i => ?_
    rw [rw'_cpt P i]
    refine hmon.trans (subset_inter hin ?_)
    rw [hp i]; exact hin
  have t2 : TrB P (Qd P' e') (Qd P e ∩ Qd P' e') ε := by
    intro r Φ hΦ ho
    rw [row_image hpl (by norm_num)] at hΦ
    refine hloc (rw' P') (Qd P' e') _ (row_gated h' (Qd_dm e') fun i z hz => gate_Qd h' hL'.off i hz)
      (Qd_open h' e') (Qd_H h' e') hVo inter_subset_right (by rw [← row_image hpl (by norm_num)]; exact hVg (by norm_num))
      (rw'_size h') (fun i => ?_) r Φ hΦ ho
    rw [rw'_cpt P' i, ← gf_congr hpl i center_box]
    refine hmon.trans (subset_inter ?_ hin)
    rw [← hp i]; exact hin
  refine le_trans (af_final ?_) (haf P P' N B δ k e e' K K' m m' η ε h h' hpl hL hL' hη0 hv t1 t2)
  have h2 : η ≤ 1 := min_le_left _ _
  have h3 : η ≤ ε / (c + 1) := min_le_right _ _
  have h4 : η ^ 2 ≤ η := by nlinarith
  have h1 : c * η ^ 2 ≤ ε :=
    calc c * η ^ 2 ≤ (c + 1) * (ε / (c + 1)) := by
          refine mul_le_mul (by linarith) (h4.trans h3) (by positivity) (by positivity)
      _ = ε := by field_simp
  linarith

end IGBlueprint.Lib.Wid.N11_4Sdm
