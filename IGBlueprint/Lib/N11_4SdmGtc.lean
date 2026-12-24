import IGBlueprint.Lib.N11_4SdmFre
import IGBlueprint.Lib.N11_4SdmCor

/-! # Node 11.4, seen twins: the gate after a cut

`exists_gate`: the gate, read in the coordinate of the rest of the path, with its lift. It misses the rest and its rails miss the new marks. -/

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

namespace IGBlueprint.Lib.Wid.N11_4Sdm

open IGBlueprint.Lib.N11_4Rno
open IGBlueprint.Lib.Wid.N11_4Rno
open IGBlueprint.Lib.N11_4Sdm (grow lim_thin land_cont lim_pt mem_ballR SameRim SameSide seenOf)

open IGBlueprint.Lib.N11_3Fin (Sg realPt_inj small_near real_cl sameReading_symm)
open IGBlueprint.Lib.Wid.N11_3Fin (heights_of)
open IGBlueprint.Lib.N11_1FinCur (cutE)
open IGBlueprint.Lib.N11_4Rdm2 (InOrder TwinTall NearOrd)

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

variable {k : ℝ} {w : Word} {a b : Stage} {t : ℝ≥0} {T T' : ℝ≥0∞} {m m' : ℂ → ℝ} {P : ℂ → ℂ} {lf : ℂ → ℝ}

open _root_.IGBlueprint.Lib.N11_4Sdm (zip_data chart_free mark_back drv_c drv_0)
open QuantumZipper (fwdHull fwdMap fwdMapInv logDerivFwd)

/-- **The gate in the coordinate after the cut.** -/
theorem exists_gate (hw : w.ordered) (h : Fine w a) (hT : T ≤ a.life) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ T) (R : _root_.IGBlueprint.Lib.N11_4Sdm.Rest k w a t T m b T' m')
    (hP : Rail P) (hl : Lft P lf) (hΩ : ∀ z ∈ box N11_1FinRail.J 0 Hh, P z ∈ H \ fwdHull a.toDrive.realDriver t)
    (hmiss : ∀ z ∈ tall, pt (P z) ∉ (cutE a T).trace)
    (hmark : ∀ z : ℂ, z.re ∈ N11_1FinRail.J → (z.im = 0 ∨ z.im = Hh) → (P z).re ∉ w.marks) :
    ∃ p : ℂ → ℂ, Rail p ∧ EqOn p (fwdMap a.toDrive.realDriver t ∘ P) (box N11_1FinRail.J 0 Hh) ∧
      Lft p (fun z => (logDerivFwd a.toDrive.realDriver t (P z)).im + lf z) ∧ (∀ z ∈ tall, pt (p z) ∉ (cutE b T').trace) ∧
      ∀ z : ℂ, z.re ∈ N11_1FinRail.J → (z.im = 0 ∨ z.im = Hh) → (p z).re ∉ (a.reword w t).marks := by
  have hW := drv_c h
  have h0 := drv_0 h
  have htl := ht.trans hT
  obtain ⟨hZ, -, -, hZp, -, hC⟩ := zip_data h ht0 htl
  have hreal : ∀ z : ℂ, z.re ∈ N11_1FinRail.J → (z.im = 0 ∨ z.im = Hh) → P z = (((P z).re : ℝ) : ℂ) := fun z h1 h2 =>
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact hP.real z h1 h2)
  have hfree := fun (z : ℂ) (h1 : z.re ∈ N11_1FinRail.J) (h2 : z.im = 0 ∨ z.im = Hh) => chart_free h ht0 htl (x := (P z).re)
    (fun s hs e => hmiss z (rail_tall h1 h2) ((N11_1Rep.pt_mem_cut h hT _).2 ⟨s, (ENNReal.coe_le_coe.2 hs).trans ht, by rw [e, ← hreal z h1 h2]⟩)) (by
      rw [← hreal z h1 h2]
      have h3 : P z ∈ closure (P '' box N11_1FinRail.J 0 Hh) :=
        ((hP.cont z (rail_tall h1 h2)).mono box_tall).mem_closure_image (tall_closure (rail_tall h1 h2))
      exact closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact hΩ w hw) h3)
  have hd : DifferentiableOn ℂ (fwdMap a.toDrive.realDriver t) (H \ fwdHull a.toDrive.realDriver t) :=
    QuantumZipper.FwdHolo.differentiableOn_fwdMap hW t.coe_nonneg
  have hup : ∀ z ∈ H \ fwdHull a.toDrive.realDriver t, 0 < (fwdMap a.toDrive.realDriver t z).im := fun z hz =>
    QuantumZipper.FwdHolo.mapsTo_fwdMap hW t.coe_nonneg hz
  have hinv : ∀ z ∈ H \ fwdHull a.toDrive.realDriver t, fwdMapInv a.toDrive.realDriver t (fwdMap a.toDrive.realDriver t z) = z := fun z hz =>
    QuantumZipper.RS.fwdMapInv_fwdMap hW h0 t.coe_nonneg hz
  have hinj : InjOn (fwdMap a.toDrive.realDriver t) (H \ fwdHull a.toDrive.realDriver t) := fun z hz z' hz' e => by
    rw [← hinv z hz, ← hinv z' hz', e]
  obtain ⟨p, hp, he⟩ := rail_ext hP hΩ hd hinj hup fun z h1 h2 => by
    obtain ⟨-, -, r, Yh, h3, h4, -⟩ := hfree z h1 h2
    exact ⟨r, Yh, h3, h4⟩
  have hbox : ∀ {z : ℂ}, z ∈ tall → (𝓝[box N11_1FinRail.J 0 Hh] z).NeBot := fun hz => mem_closure_iff_nhdsWithin_neBot.1 (tall_closure hz)
  refine ⟨p, hp, he, ?_, fun z hz hz' => ?_, fun z h1 h2 hz' => ?_⟩
  · refine lft_ext (Y := fwdMap a.toDrive.realDriver t) (l := fun z => (logDerivFwd a.toDrive.realDriver t z).im) hP he hΩ hC.isOpen hd ?_ ?_ hl
      fun z h1 h2 => (hfree z h1 (Or.inl h2)).1
    · intro z hz
      exact (Complex.continuous_im.continuousAt.comp (N6_3Arg.continuousAt_logDerivFwd hW t.coe_nonneg hz)).continuousWithinAt
    · intro z hz
      rw [InteractingSLE.Ito.deriv_fwdMap_eq_exp hW t.coe_nonneg hz]
      refine ⟨Complex.exp_ne_zero _, ?_⟩
      rw [Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      exact (Complex.re_add_im _).symm
  · obtain ⟨s, h3, h4⟩ := (N11_1Rep.pt_mem_cut R.fine R.le _).1 hz'
    have h5 := R.tip s h3
    have hcl : ∀ {ζ : ℂ}, ζ ∈ tall → pt (p ζ) ∈ closure half := fun {ζ} hζ => by
      have h6 : p ζ ∈ closure (p '' box N11_1FinRail.J 0 Hh) := ((hp.cont ζ hζ).mono box_tall).mem_closure_image (tall_closure hζ)
      exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact hp.up w hw) h6, rfl⟩
    have h6 : a.zipChart t (pt (p z)) = pt (P z) := by
      have := hbox hz
      have h7 : Tendsto (fun ζ => pt (p ζ)) (𝓝[box N11_1FinRail.J 0 Hh] z) (𝓝[closure half] (pt (p z))) := tendsto_nhdsWithin_iff.2
        ⟨pt_open.continuous.continuousAt.tendsto.comp ((hp.cont z hz).mono box_tall), by
          filter_upwards [self_mem_nhdsWithin] with ζ hζ using hcl (box_tall hζ)⟩
      have h8 := (hZ.cont _ (hcl hz)).tendsto.comp h7
      have h9 : Tendsto (fun ζ => pt (P ζ)) (𝓝[box N11_1FinRail.J 0 Hh] z) (𝓝 (pt (P z))) :=
        pt_open.continuous.continuousAt.tendsto.comp ((hP.cont z hz).mono box_tall)
      refine tendsto_nhds_unique h8 (h9.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with ζ hζ
      show pt (P ζ) = a.zipChart t (pt (p ζ))
      rw [he hζ, Function.comp_apply, hZp _ (hup _ (hΩ ζ hζ)), hinv _ (hΩ ζ hζ)]
    rw [h4, h6] at h5
    refine hmiss z hz ((N11_1Rep.pt_mem_cut h hT _).2 ⟨t + s, ?_, (pt_inj h5).symm⟩)
    rw [R.time] at h3
    rw [ENNReal.coe_add, add_comm]
    exact (add_le_add h3 le_rfl).trans (tsub_add_cancel_of_le ht).le
  · obtain ⟨-, h3, r, Yh, h4, h5, h6⟩ := hfree z h1 h2
    refine hmark z h1 h2 (mark_back h hw htl h3 ?_)
    have hz := rail_tall h1 h2
    have := hbox hz
    have h7 : Tendsto P (𝓝[box N11_1FinRail.J 0 Hh] z) (𝓝 (((P z).re : ℝ) : ℂ)) := by
      have := (hP.cont z hz).mono box_tall
      rw [ContinuousWithinAt, hreal z h1 h2] at this
      simpa using this
    have h8 : p z = Yh (P z).re := by
      refine tendsto_nhds_unique ((hp.cont z hz).mono box_tall) (((h4.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds
        (mem_ball_self h4.pos))).tendsto.comp h7).congr' ?_)
      filter_upwards [self_mem_nhdsWithin, h7.eventually (ball_mem_nhds _ h4.pos)] with ζ hζ hζb
      rw [he hζ]; exact h4.eq ⟨hζb, hP.up ζ hζ⟩
    rwa [← h6, ← h8]

end IGBlueprint.Lib.Wid.N11_4Sdm
