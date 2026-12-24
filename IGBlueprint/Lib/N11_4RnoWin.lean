import IGBlueprint.Lib.N11_4RnoTie
import IGBlueprint.Lib.N11_4RnoTim
import IGBlueprint.Lib.N11_3WidClsB
import IGBlueprint.Lib.N11_1WidRNearVan

/-! # Node 11.4, `NearOrd`: the window of a gate

`Ub_eq`: off the records the two physical domains are equal in the window. `free_match`: a free access in the window has equal readings. -/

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

/-- The open band around the gate off the record. -/
def Ub (P : Partition n) (e : Curve) (i : Fin n) (R : ℝ) : Set ℂ :=
  {z ∈ Qd P e | |Real.log ‖z‖ - Real.log ‖gf P i rCenter‖| < R}

/-- The band of one gate. -/
def Zi (P : Partition n) (i : Fin n) (R : ℝ) : Region := band (level (P.place i rCenter)) R

variable {e e' : Curve} {i : Fin n}

theorem level_center (h : P.valid N B δ) (i : Fin n) : level (P.place i rCenter) = Real.log ‖gf P i rCenter‖ := by
  rw [place_eq h i center_box]; rfl

theorem Zi_nearby (P : Partition n) (i : Fin n) (R : ℝ) : Zi P i R ⊆ P.nearby R := fun _ hx => mem_iUnion.2 ⟨i, hx⟩

theorem mem_Zi (h : P.valid N B δ) {z : ℂ} (hz : z ≠ 0) : pt z ∈ Zi P i R ↔ |Real.log ‖z‖ - Real.log ‖gf P i rCenter‖| ≤ R := by
  unfold Zi; rw [mem_band hz, level_center h]

omit [Tall] in
theorem lvl_cont {l : ℝ} {z : ℂ} (h0 : z ≠ 0) : ContinuousAt (fun w : ℂ => |Real.log ‖w‖ - l|) z :=
  (((Real.continuousAt_log (norm_ne_zero_iff.2 h0)).comp continuous_norm.continuousAt).sub continuousAt_const).abs

theorem mem_Zi_int (h : P.valid N B δ) {z : ℂ} (hz : z ≠ 0) (hl : |Real.log ‖z‖ - Real.log ‖gf P i rCenter‖| < R) :
    pt z ∈ interior (Zi P i R) := by
  have ho : IsOpen {w : ℂ | w ≠ 0 ∧ |Real.log ‖w‖ - Real.log ‖gf P i rCenter‖| < R} := isOpen_iff_mem_nhds.2 fun w hw =>
    inter_mem (isOpen_ne.mem_nhds hw.1) ((lvl_cont hw.1).eventually (gt_mem_nhds hw.2))
  refine mem_interior.2 ⟨pt '' {w : ℂ | w ≠ 0 ∧ |Real.log ‖w‖ - Real.log ‖gf P i rCenter‖| < R}, ?_, pt_open.isOpenMap _ ho, ⟨z, ⟨hz, hl⟩, rfl⟩⟩
  rintro _ ⟨w, hw, rfl⟩
  exact (mem_Zi h hw.1).2 hw.2.le

omit [Tall] in
theorem ne_of_H {z : ℂ} (hz : z ∈ H) : z ≠ 0 := fun e => by
  have h1 : (0 : ℝ) < z.im := hz
  rw [e] at h1; exact lt_irrefl _ h1

theorem Ub_open (h : P.valid N B δ) : IsOpen (Ub P e i R) :=
  isOpen_iff_mem_nhds.2 fun _ hz => inter_mem ((Qd_open h e).mem_nhds hz.1)
    ((lvl_cont (ne_of_H (Qd_H h e hz.1))).eventually (gt_mem_nhds hz.2))

/-- One half of the match of the records in a window. -/
theorem wd_maps (h : P.valid N B δ) (h' : P'.valid N B δ) {Z : Region} (hr : P.d.region ∩ Z = P'.d.region ∩ Z)
    (he : e.trace ⊆ closure half) (he' : e'.trace ⊆ closure half)
    (hm : ∀ x ∈ (P.physical e).trace, x ∈ Z → x ∈ (P'.physical e').trace) {w : ℂ} (hw : w ∈ wn P Z)
    (ht : pt w ∈ (e.map P.core).trace) : pt (tr P P' w) ∈ (e'.map P'.core).trace := by
  have h1 := fc_tr h h' hr hw
  have h2 := hm (P.d.f (pt w)) (by rw [trace_phys h he]; exact mem_image_of_mem _ ht) (interior_subset hw.2)
  rw [trace_phys h' he'] at h2
  obtain ⟨u, hu, e1⟩ := h2
  have h3 : P.d.f (pt w) = P'.d.f (pt (tr P P' w)) := by rw [(fc_pt h.1 hw.1).1, (fc_pt h'.1 h1.1).1, h1.2]
  have h4 : u ∈ closure half := by
    rw [trace_core h' he'] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    exact core_closure h' (he' hv)
  have h5 := bd_region h'.1 h4 (e1.trans h3 ▸ mem_image_of_mem _ (mem_image_of_mem _ h1.1))
  obtain ⟨v, hv, rfl⟩ := h5
  rw [← inj_f h' hv h1.1 (e1.trans h3)]
  exact hu

omit [Tall] in
theorem trace_match {Z : Region} {c c' : Curve} (hm : OrderedMatch Z c c') :
    (∀ x ∈ c.trace, x ∈ Z → x ∈ c'.trace) ∧ ∀ x ∈ c'.trace, x ∈ Z → x ∈ c.trace := by
  obtain ⟨u, hu⟩ := hm
  constructor
  · rintro _ ⟨t, ht, rfl⟩ hZ
    have e1 := N17_2Chart.run_coe c ⟨t, ht⟩
    simp only at e1
    rw [e1] at hZ ⊢
    rw [hu _ (Or.inl hZ)]
    exact N17_2Chart.rep_mem_trace _ _
  · rintro _ ⟨t, ht, rfl⟩ hZ
    have e1 := N17_2Chart.run_coe c' ⟨t, ht⟩
    simp only at e1
    have h1 := hu (u.symm ⟨t, ht⟩)
    rw [OrderIso.apply_symm_apply] at h1
    rw [e1] at hZ ⊢
    rw [← h1 (Or.inr hZ)]
    exact N17_2Chart.rep_mem_trace _ _

/-- **Off the records the two physical domains are equal in the window of the gate.** -/
theorem Ub_eq (h : P.valid N B δ) (h' : P'.valid N B δ) (hpl : ∀ i, EqOn (P.place i) (P'.place i) withRails)
    (hr : P.d.region ∩ Zi P i R = P'.d.region ∩ Zi P i R) (he : e.trace ⊆ closure half) (he' : e'.trace ⊆ closure half)
    (hm : OrderedMatch (Zi P i R) (P.physical e) (P'.physical e')) : Ub P e i R = Ub P' e' i R := by
  have hb : BijOn (tr P P') (Wd P (Zi P i R) e) (Wd P' (Zi P i R) e') := by
    have hb := tr_bij h h' hr
    refine ⟨fun w hw => ⟨hb.mapsTo hw.1, fun ht => hw.2 ?_⟩, hb.injOn.mono sdiff_subset, fun w hw => ?_⟩
    · have h1 := wd_maps h' h hr.symm he' he (trace_match hm).2 (hb.mapsTo hw.1) ht
      have h2 := fc_tr h h' hr hw.1
      have h3 := fc_tr h' h hr.symm (hb.mapsTo hw.1)
      rw [h2.2] at h3
      rwa [(fc_inj h.1) h3.1 hw.1.1 h3.2] at h1
    · obtain ⟨v, hv, rfl⟩ := hb.surjOn hw.1
      exact ⟨v, ⟨hv, fun ht => hw.2 (wd_maps h h' hr he he' (trace_match hm).1 hv ht)⟩, rfl⟩
  have hc : gf P i rCenter = gf P' i rCenter := gf_congr hpl i center_box
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨((Qd_swap h h' hr hb (mem_Zi_int h (ne_of_H (Qd_H h e h1)) h2)).1 h1).1, hc ▸ h2⟩
  · rintro ⟨h1, h2⟩
    rw [← hc] at h2
    exact ⟨(Qd_swap h h' hr hb (mem_Zi_int h (ne_of_H (Qd_H h' e' h1)) h2)).2 h1, h2⟩

/-- **A free access in the window**: the two readings agree, and the change of the charts has a limit there. -/
theorem free_match (h : P.valid N B δ) (h' : P'.valid N B δ) {Z : Region} (ha : P.d.agrees P'.d Z) {ι : Type*} {F : Filter ι} [F.NeBot]
    {φ φ' : ι → ℂ} (h1 : ∀ᶠ j in F, φ j ∈ H) (h2 : ∀ᶠ j in F, φ' j ∈ H) (h3 : ∀ᶠ j in F, fc P.d (φ j) = fc P'.d (φ' j)) {v v' : ℝ}
    (hv : Tendsto φ F (𝓝 (v : ℂ))) (hv' : Tendsto φ' F (𝓝 (v' : ℂ))) (hZ : P.d.f (realPt v) ∈ Z) :
    P.d.sameReading P'.d (realPt v) (realPt v') ∧ P.d.f (realPt v) = P'.d.f (realPt v') ∧
      Tendsto (localCoord (InverseOn P'.d.f half ∘ P.d.f)) (𝓝[H] (v : ℂ)) (𝓝 (v' : ℂ)) := by
  obtain ⟨u, hu, hu1, hu2, hu3⟩ := ha.2.1 (realPt v) (real_cl v) hZ
  have hlift : ∀ {t : ℝ} {G : Filter ι} {M : ι → ℂ}, Tendsto M G (𝓝 (t : ℂ)) → (∀ᶠ z in G, M z ∈ H) →
      Tendsto (fun z => pt (M z)) G (𝓝[half] (realPt t)) := fun hM hm =>
    tendsto_nhdsWithin_iff.2 ⟨pt_open.continuous.continuousAt.tendsto.comp hM, by
      filter_upwards [hm] with z hz using mem_image_of_mem _ hz⟩
  have e1 : u = realPt v' := by
    refine tendsto_nhds_unique (hu3.comp (hlift hv h1)) (Tendsto.congr' ?_ ((hlift hv' h2).mono_right nhdsWithin_le_nhds))
    filter_upwards [h1, h2, h3] with j a1 a2 a3
    have e1 : P.d.f (pt (φ j)) = P'.d.f (pt (φ' j)) := by rw [(fc_pt h.1 a1).1, a3, (fc_pt h'.1 a2).1]
    have hm : pt (φ' j) ∈ half := mem_image_of_mem _ a2
    show _ = InverseOn P'.d.f half (P.d.f (pt (φ j)))
    rw [e1]
    obtain ⟨b1, b2⟩ := f_nc h' (mem_image_of_mem P'.d.f hm)
    exact (h'.1.2.1.1.2.2.1.injOn b1 hm b2).symm
  subst e1
  refine ⟨hu2, hu1, ?_⟩
  have h5 : Tendsto pt (𝓝[H] (v : ℂ)) (𝓝[half] (realPt v)) :=
    tendsto_nhdsWithin_iff.2 ⟨pt_open.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with z hz using mem_image_of_mem _ hz⟩
  have h6 : ContinuousAt value (realPt v') := N4_5.continuousAt_value (OnePoint.coe_ne_infty _)
  exact h6.tendsto.comp (hu3.comp h5)

end IGBlueprint.Lib.Wid.N11_4Rno
