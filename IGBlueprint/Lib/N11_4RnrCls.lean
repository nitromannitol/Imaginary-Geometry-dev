import IGBlueprint.Lib.N11_4RnrLoc
import IGBlueprint.Lib.N11_3WidClsB
import IGBlueprint.Lib.N11_4RdrDefs

/-! # Node 11.3, the piece of the band: matching banks on the pieces at the gates give close initial laws in the gates

`N11_3WidCls` and `N11_3WidClsB` with `Seen` (the two charts agree on the component of the band which holds the center of the gate) for
`ChordData.agrees` in the whole band. -/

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
open IGBlueprint.Lib.Wid.N11_1FinCov (local_piece pc pc_clop band_op)
open IGBlueprint.Lib.N11_4Rdr (piece AgreeAt)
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

namespace IGBlueprint.Lib.Wid.N11_3Fin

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

/-- The two charts agree on the piece of the band at each gate. -/
def Seen (P P' : Partition n) (R : ℝ) : Prop :=
  ∀ i, AgreeAt P.d P'.d (band (level (P.place i rCenter)) R) (P.place i rCenter)

theorem mem_band {l : ℝ} {z : ℂ} (hz : z ≠ 0) (hl : |Real.log ‖z‖ - l| < R) : pt z ∈ band l R := by
  have h := abs_lt.1 hl
  refine ⟨?_, ?_⟩
  · rintro (h1 | ⟨-, h1⟩)
    · exact OnePoint.coe_ne_infty _ h1
    · have : l + R < Real.log ‖z‖ := h1
      linarith [h.2]
  · rintro (h1 | ⟨-, h1⟩)
    · exact hz (pt_inj h1)
    · have : Real.log ‖z‖ < l - R := h1
      linarith [h.1]

theorem center_pt (h : P.valid N B δ) (i : Fin n) : P.place i rCenter = pt (gf P i rCenter) := by
  have h1 := gp_up h i center_box
  show P.d.f (P.gate i rCenter) = _
  rw [gf_eq h i (box_tall center_box), gate_pt h i (box_tall center_box), (fc_pt h.1 h1).1]

/-- The piece of the plane band goes into the piece of the band. -/
theorem pc_piece (h : P.valid N B δ) (i : Fin n) (hR : 0 < R) :
    pt '' pc (dm P.d) R (gf P i rCenter) ⊆ piece P.d (band (level (P.place i rCenter)) R) (P.place i rCenter) := by
  have hq : gf P i rCenter ∈ dm P.d ∩ {z | |Real.log ‖z‖ - Real.log ‖gf P i rCenter‖| < R} :=
    ⟨gf_mem h i center_box, by show |_| < R; rw [sub_self, abs_zero]; exact hR⟩
  refine (isPreconnected_connectedComponentIn.image pt pt_open.continuous.continuousOn).subset_connectedComponentIn ?_ ?_
  · rw [center_pt h i]; exact mem_image_of_mem _ (mem_connectedComponentIn hq)
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := connectedComponentIn_subset _ _ hz
    refine ⟨pt_dm h.1 ▸ mem_image_of_mem _ h1, mem_band (fun e => ?_) h2⟩
    have h3 : (0 : ℝ) < z.im := dm_H h.1 h1
    rw [e] at h3; exact lt_irrefl _ h3

theorem pc_other (h : Pr P P' N B δ) (ha : Seen P P' R) (hR : 0 < R) (i : Fin n) : pc (dm P.d) R (gf P i rCenter) ⊆ dm P'.d := by
  intro z hz
  have h1 := pc_piece h.v i hR (mem_image_of_mem _ hz)
  rw [(ha i).same] at h1
  have h2 := (connectedComponentIn_subset _ _ h1).1
  rw [← pt_dm h.v'.1] at h2
  obtain ⟨w, hw, e⟩ := h2
  rwa [← pt_inj e]

theorem Seen.symm (h : Pr P P' N B δ) (ha : Seen P P' R) : Seen P' P R := fun i => by
  have e : P'.place i rCenter = P.place i rCenter := by
    rw [center_pt h.v' i, center_pt h.v i, gf_congr h.pl i center_box]
  rw [e]
  exact ⟨(ha i).same.symm, (ha i).right, (ha i).left⟩

theorem Pr.symm (h : Pr P P' N B δ) : Pr P' P N B δ where
  v := h.v'
  v' := h.v
  pl i := (h.pl i).symm
  co := h.co.symm
  rd i z hz := by
    rcases h.rd i z hz with ⟨a, b⟩ | ⟨a, b⟩ | ⟨s, x, hx, y, hy, a, b, c⟩
    · exact Or.inl ⟨b, a⟩
    · exact Or.inr (Or.inl ⟨b, a⟩)
    · exact Or.inr (Or.inr ⟨s, y, hy, x, hx, b, a, c.symm⟩)

/-- **The piece is the same in the two domains and in their common part.** -/
theorem comp_eq (h : Pr P P' N B δ) (ha : Seen P P' R) (hR : 0 < R) (i : Fin n) :
    connectedComponentIn (Vb P P' i R) (gf P i rCenter) = pc (dm P.d) R (gf P i rCenter) := by
  have hq : gf P i rCenter ∈ dm P.d ∩ {z | |Real.log ‖z‖ - Real.log ‖gf P i rCenter‖| < R} :=
    ⟨gf_mem h.v i center_box, by show |_| < R; rw [sub_self, abs_zero]; exact hR⟩
  refine Subset.antisymm (connectedComponentIn_mono _ fun z hz => ⟨hz.1.1, hz.2⟩) ?_
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hq) fun z hz => ?_
  have h1 := connectedComponentIn_subset _ _ hz
  exact ⟨⟨h1.1, pc_other h ha hR i hz⟩, h1.2⟩

theorem Vb_symm (h : Pr P P' N B δ) (i : Fin n) : Vb P' P i R = Vb P P' i R := by
  unfold Vb Dc
  rw [inter_comm, ← gf_congr h.pl i center_box]

theorem comp_eq' (h : Pr P P' N B δ) (ha : Seen P P' R) (hR : 0 < R) (i : Fin n) :
    connectedComponentIn (Vb P P' i R) (gf P i rCenter) = pc (dm P'.d) R (gf P i rCenter) := by
  have := comp_eq h.symm (ha.symm h) hR i
  rwa [Vb_symm h i, ← gf_congr h.pl i center_box] at this

/-- The rim of the piece in the band is off both domains. -/
theorem rim_off (h : Pr P P' N B δ) (ha : Seen P P' R) (hR : 0 < R) (i : Fin n) {p : ℂ}
    (hp : p ∈ frontier (connectedComponentIn (Vb P P' i R) (gf P i rCenter)))
    (hl : |Real.log ‖p‖ - Real.log ‖gf P i rCenter‖| < R) : p ∉ dm P.d ∧ p ∉ dm P'.d := by
  have hO : IsOpen (connectedComponentIn (Vb P P' i R) (gf P i rCenter)) := (Vb_open h i).connectedComponentIn
  have hcl := frontier_subset_closure hp
  rw [hO.frontier_eq] at hp
  refine ⟨fun h1 => hp.2 ?_, fun h1 => hp.2 ?_⟩
  · rw [comp_eq h ha hR i] at hcl ⊢
    exact (pc_clop (dm_open h.v.1) (dm_H h.v.1)).cl p h1 hl hcl
  · rw [comp_eq' h ha hR i] at hcl ⊢
    exact (pc_clop (dm_open h.v'.1) (dm_H h.v'.1)).cl p h1 hl hcl

/-- **An access of the piece.** -/
theorem acc_piece (h : Pr P P' N B δ) (ha : Seen P P' R) (i : Fin n) (hR : 0 < R) {p : ℂ} (hp0 : p ≠ 0)
    (hpR : |Real.log ‖p‖ - Real.log ‖gf P i rCenter‖| < R) (𝒰 : Ultrafilter ℂ)
    (h𝒰 : (𝒰 : Filter ℂ) ≤ 𝓝[connectedComponentIn (Vb P P' i R) (gf P i rCenter)] p) {x y : ℝ}
    (hx : Tendsto (nc P.d) 𝒰 (𝓝 (x : ℂ))) (hy : Tendsto (nc P'.d) 𝒰 (𝓝 (y : ℂ))) :
    P.d.sameReading P'.d (realPt x) (realPt y) ∧
      ∃ γ, Acc (Dc P P') (nc P.d) (nc P'.d) (gf P i rCenter) γ x y := by
  set O := connectedComponentIn (Vb P P' i R) (gf P i rCenter) with hO
  have hOV : O ⊆ Vb P P' i R := connectedComponentIn_subset _ _
  have hmO : ∀ᶠ z in (𝒰 : Filter ℂ), z ∈ O := h𝒰 self_mem_nhdsWithin
  have hcp : Tendsto (fun z : ℂ => z) 𝒰 (𝓝 p) := h𝒰.trans nhdsWithin_le_nhds
  have hc := f_cont h.v (realPt x) (real_cl x).1
  -- the image of the access
  have hlift : ∀ {t : ℝ} {M : ℂ → ℂ}, Tendsto M 𝒰 (𝓝 (t : ℂ)) → (∀ᶠ z in (𝒰 : Filter ℂ), M z ∈ H) →
      Tendsto (fun z => pt (M z)) 𝒰 (𝓝[half] (realPt t)) := fun hM hm =>
    tendsto_nhdsWithin_iff.2 ⟨pt_open.continuous.continuousAt.tendsto.comp hM, by
      filter_upwards [hm] with z hz using mem_image_of_mem _ hz⟩
  have hm1 : ∀ᶠ z in (𝒰 : Filter ℂ), nc P.d z ∈ H := by
    filter_upwards [hmO] with z hz using nc_mem (hOV hz).1.1
  have hm2 : ∀ᶠ z in (𝒰 : Filter ℂ), nc P'.d z ∈ H := by
    filter_upwards [hmO] with z hz using nc_mem (hOV hz).1.2
  have hfp : P.d.f (realPt x) = pt p := by
    have h1 := hc.tendsto.comp ((hlift hx hm1).mono_right (nhdsWithin_mono _ subset_closure))
    refine tendsto_nhds_unique h1 (Tendsto.congr' ?_ (pt_open.continuous.continuousAt.tendsto.comp hcp))
    filter_upwards [hmO] with z hz
    show pt z = P.d.f (pt (nc P.d z))
    rw [(fc_pt h.v.1 (nc_mem (hOV hz).1.1)).1, fc_nc (hOV hz).1.1]
  -- a half ball at the access
  have hUo : IsOpen (pt '' {z : ℂ | z ≠ 0 ∧ |Real.log ‖z‖ - Real.log ‖gf P i rCenter‖| < R}) := by
    refine pt_open.isOpenMap _ (isOpen_iff_mem_nhds.2 fun z hz => inter_mem (isOpen_ne.mem_nhds hz.1) ?_)
    have hc : ContinuousAt (fun w : ℂ => |Real.log ‖w‖ - Real.log ‖gf P i rCenter‖|) z :=
      (((Real.continuousAt_log (norm_ne_zero_iff.2 hz.1)).comp continuous_norm.continuousAt).sub continuousAt_const).abs
    exact hc.eventually (gt_mem_nhds hz.2)
  obtain ⟨r, hr, hball⟩ := small_near x hc (hUo.mem_nhds (by rw [hfp]; exact ⟨p, ⟨hp0, hpR⟩, rfl⟩))
  have hbV : ∀ z ∈ ball (x : ℂ) r ∩ H, fc P.d z ∈ dm P.d ∩ {z | |Real.log ‖z‖ - Real.log ‖gf P i rCenter‖| < R} := fun z hz => by
    obtain ⟨w, ⟨h1, h2⟩, h3⟩ := hball z hz
    rw [(fc_pt h.v.1 hz.2).1] at h3
    rw [pt_inj h3] at h1 h2
    have h4 : fc P.d z ∈ dm P.d := mem_image_of_mem _ hz.2
    exact ⟨h4, h2⟩
  have hpc : IsPreconnected (fc P.d '' (ball (x : ℂ) r ∩ H)) :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _
      ((fc_diff h.v.1).continuousOn.mono inter_subset_right)
  have hbO : fc P.d '' (ball (x : ℂ) r ∩ H) ⊆ O := by
    obtain ⟨z, hz1, hz2, hz3⟩ := (hmO.and (hm1.and (hx.eventually (ball_mem_nhds _ hr)))).exists
    have e : O = connectedComponentIn (dm P.d ∩ {z | |Real.log ‖z‖ - Real.log ‖gf P i rCenter‖| < R}) z := by
      have hz1' := hz1
      rw [hO, comp_eq h ha hR i] at hz1' ⊢
      exact connectedComponentIn_eq hz1'
    rw [e]
    exact hpc.subset_connectedComponentIn ⟨nc P.d z, ⟨hz3, hz2⟩, fc_nc (hOV hz1).1.1⟩ (by
      rintro _ ⟨w, hw, rfl⟩; exact hbV w hw)
  -- near the access the chart goes into the piece
  have hev' : ∀ᶠ z in 𝓝[half] (realPt x), P.d.f z ∈ piece P.d (band (level (P.place i rCenter)) R) (P.place i rCenter) := by
    have h1 : pt '' ball (x : ℂ) r ∈ 𝓝 (realPt x) := pt_open.isOpenMap.image_mem_nhds (ball_mem_nhds _ hr)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with z hz hz'
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨w', hw', e⟩ := hz'
    rw [pt_inj e] at hw'
    rw [(fc_pt h.v.1 hw).1]
    refine pc_piece h.v i hR (mem_image_of_mem _ ?_)
    rw [← comp_eq h ha hR i]
    exact hbO (mem_image_of_mem _ ⟨hw', hw⟩)
  obtain ⟨v, hv, hv1, hv2, hv3⟩ := (ha i).left (realPt x) (real_cl x) (by rw [hfp]; exact mem_band hp0 hpR) hev'
  have hinv : ∀ z ∈ Dc P P', InverseOn P'.d.f half (P.d.f (pt (nc P.d z))) = pt (nc P'.d z) := fun z hz => by
    have e1 : P.d.f (pt (nc P.d z)) = P'.d.f (pt (nc P'.d z)) := by
      rw [(fc_pt h.v.1 (nc_mem hz.1)).1, fc_nc hz.1, (fc_pt h.v'.1 (nc_mem hz.2)).1, fc_nc hz.2]
    have hm : pt (nc P'.d z) ∈ half := mem_image_of_mem _ (nc_mem hz.2)
    rw [e1]
    obtain ⟨b1, b2⟩ := f_nc h.v' (mem_image_of_mem P'.d.f hm)
    exact h.v'.1.2.1.1.2.2.1.injOn b1 hm b2
  have hvy : v = realPt y := by
    have h1 := hv3.comp (hlift hx hm1)
    refine tendsto_nhds_unique h1 (Tendsto.congr' ?_ ((hlift hy hm2).mono_right nhdsWithin_le_nhds))
    filter_upwards [hmO] with z hz using (hinv z (hOV hz).1).symm
  refine ⟨hvy ▸ hv2, ?_⟩
  -- the path
  have hin : ∀ t ∈ Ico (0 : ℝ) 1, (x + r / 2 * (1 - t) * Complex.I : ℂ) ∈ ball (x : ℂ) r ∩ H := fun t ht => by
    have h1 := ht.1; have h2 := ht.2
    constructor
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one]
      have : (r / 2 * (1 - t) : ℂ) = ((r / 2 * (1 - t) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by apply mul_nonneg <;> linarith)]
      nlinarith
    · show 0 < (x + r / 2 * (1 - t) * Complex.I : ℂ).im
      have : (x + r / 2 * (1 - t) * Complex.I : ℂ).im = r / 2 * (1 - t) := by simp
      rw [this]
      apply mul_pos <;> linarith
  have hev : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Ico (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one (α := ℝ)))] with t ht ht'
    exact ⟨le_of_lt ht', ht⟩
  have hlx : Tendsto (fun t : ℝ => (x + r / 2 * (1 - t) * Complex.I : ℂ)) (𝓝[<] 1) (𝓝 (x : ℂ)) := by
    have : ContinuousAt (fun t : ℝ => (x + r / 2 * (1 - t) * Complex.I : ℂ)) 1 := by fun_prop
    have h := this.tendsto
    norm_num at h
    exact h.mono_left nhdsWithin_le_nhds
  have hmem : ∀ t ∈ Ico (0 : ℝ) 1, fc P.d (x + r / 2 * (1 - t) * Complex.I) ∈ O := fun t ht =>
    hbO (mem_image_of_mem _ (hin t ht))
  have hw : gf P i rCenter ∈ Vb P P' i R := ⟨h.gf_dc i center_box, by rw [sub_self, abs_zero]; exact hR⟩
  refine acc_pre (joined h.duo.op isPreconnected_connectedComponentIn (hOV.trans fun z hz => hz.1)
    (mem_connectedComponentIn hw) (hmem 0 ⟨le_rfl, zero_lt_one⟩)) (γ := fun t => fc P.d (x + r / 2 * (1 - t) * Complex.I))
    ⟨?_, rfl, fun t ht => (hOV (hmem t ht)).1, ?_, ?_⟩
  · exact (fc_diff h.v.1).continuousOn.comp (f := fun t : ℝ => (x + r / 2 * (1 - t) * Complex.I : ℂ)) (by fun_prop)
      fun t ht => (hin t ht).2
  · refine hlx.congr' ?_
    filter_upwards [hev] with t ht using (nc_fc h.v.1 (hin t ht).2).symm
  · have h1 : Tendsto (fun t : ℝ => pt (x + r / 2 * (1 - t) * Complex.I)) (𝓝[<] 1) (𝓝[half] (realPt x)) :=
      tendsto_nhdsWithin_iff.2 ⟨pt_open.continuous.continuousAt.tendsto.comp hlx, by
        filter_upwards [hev] with t ht using mem_image_of_mem _ (hin t ht).2⟩
    have h2 := hv3.comp h1
    rw [hvy] at h2
    have h3 : ContinuousAt value (realPt y) := N4_5.continuousAt_value (OnePoint.coe_ne_infty _)
    refine (h3.tendsto.comp h2).congr' ?_
    filter_upwards [hev] with t ht
    have h4 := hinv _ (hOV (hmem t ht)).1
    rw [nc_fc h.v.1 (hin t ht).2] at h4
    show value (InverseOn P'.d.f half (P.d.f (pt _))) = _
    rw [h4]; rfl

/-- **The difference of the initial means is small in the gates.** -/
theorem piece_van (n : ℕ) {k B ε : ℝ} (hk : 0 < k) (hB : 0 < B) (hε : 0 < ε) : ∃ R₀ : ℝ, 0 < R₀ ∧
    ∀ (R : ℝ) (P P' : Partition n) (N : ℕ) (δ : ℝ), R₀ ≤ R → Pr P P' N B δ → Seen P P' R →
      ∀ i, Van ε fun z => Ei k P (P.d.w.mean k) i z - Ei k P' (P'.d.w.mean k) i z := by
  have hlam : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk)
  obtain ⟨η, hη, hη1, τ, hτ, R₁, hR₁, hcl⟩ := mn_close (chi k) (B := lam k * (1 + B)) (by positivity) hε
  obtain ⟨M, hM, hlev⟩ := exists_levels hη hη1
  refine ⟨max R₁ M, by positivity, fun R P P' N δ hR h ha i => ?_⟩
  have hRR : R₁ ≤ R := (le_max_left _ _).trans hR
  have hRM : M ≤ R := (le_max_right _ _).trans hR
  have hR0 : 0 < R := hR₁.trans_le hRR
  set O := connectedComponentIn (Vb P P' i R) (gf P i rCenter) with hO
  have hOV : O ⊆ Vb P P' i R := connectedComponentIn_subset _ _
  have hVo : IsOpen (Vb P P' i R) := Vb_open h i
  have hOo : IsOpen O := hVo.connectedComponentIn
  have hinn : ∀ z ∈ inn η, z ∈ box IGBlueprint.Lib.N11_1FinRail.J 0 Hh := fun z hz => inn_box hη hη1 hz
  have hw : gf P i rCenter ∈ Vb P P' i R := ⟨h.gf_dc i center_box, by rw [sub_self, abs_zero]; exact hR0⟩
  have hct := ct_inn (η := η) hη1
  have hFO : gf P i '' inn η ⊆ O := by
    refine ((inn_convex η).isPreconnected.image _ ((gf_diff h.v i).continuousOn.mono hinn)).subset_connectedComponentIn
      ⟨_, hct, by rw [ct_center]⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    have h1 := hlev (gf P i) (dm P.d) (gate_gt h.v i).gated (dm_H h.v.1) z hz
    rw [ct_center] at h1
    exact ⟨h.gf_dc i (hinn z hz), h1.trans_le hRM⟩
  have hg' : Gt (dm P'.d) (nc P'.d) (gf P i) (gp P' i) := by
    have h1 := gate_gt h.v' i
    refine ⟨h1.ch, fun z hz => (h.gf_dc i hz).2, gf_diff h.v i, fun z hz => ?_, h1.rail⟩
    rw [gf_congr h.pl i hz]; exact h1.eq z hz
  have key := hcl (dm P.d) (dm P'.d) (nc P.d) (nc P'.d) (gf P i) (gp P i) (gp P' i) (lf P i) (lf P' i)
    (P.d.w.mean k) (P'.d.w.mean k) (bd P.d.w) (bd P'.d.w) (P.d.w.heights k) (P'.d.w.heights k) O R 0
    (gate_gt h.v i) hg' (lf_spec h.v i) (lf_spec h.v' i)
    (word_dat hk h.v.1.1.1 fun s r hr => (h.v.2.1 s).2 r hr) (word_dat hk h.v'.1.1.1 fun s r hr => (h.v'.2.1 s).2 r hr)
    (dm_H h.v.1) (h.rails i) hOo (hOV.trans fun z hz => hz.1) hRR
    (fun z hz => by rw [ct_center]; exact (hOV hz).2) hFO (fun z _ => harmonicAt_const (0 : ℝ))
    (fun _ _ => le_rfl) (fun _ _ => hτ.le) fun p hp hpl => Or.inr ?_
  · exact key
  rw [ct_center] at hpl
  have hOH : ∀ z ∈ O, z ∈ H := fun z hz => dm_H h.v.1 (hOV hz).1.1
  have hp0 : p ≠ 0 := fun e => by
    subst e
    set l := Real.log ‖gf P i rCenter‖ with hl
    obtain ⟨z, hz, hzO⟩ := Metric.mem_closure_iff.1 (frontier_subset_closure hp) (Real.exp (l - R)) (Real.exp_pos _)
    have h1 := (abs_lt.1 (hOV hz).2).1
    have h2 : 0 < ‖z‖ := norm_pos_iff.2 fun e => by
      have h3 : (0 : ℝ) < z.im := hOH z hz
      rw [e] at h3; exact lt_irrefl _ h3
    rw [dist_eq_norm, zero_sub, norm_neg] at hzO
    have h3 := (Real.log_lt_log h2 hzO)
    rw [Real.log_exp] at h3
    linarith
  obtain ⟨h1, h1'⟩ := rim_off h ha hR0 i hp hpl
  refine ⟨h1, h1', fun 𝒰 h𝒰 x y hx hy hxb hyb hxq hyq => ?_⟩
  obtain ⟨e1, γ, A⟩ := acc_piece h ha i hR0 hp0 hpl 𝒰 h𝒰 hx hy
  obtain ⟨e2, e3⟩ := heights_of (k := k) h.v h.v' (fun h => hxb (mem_bd.2 h)) (fun h => hyb (mem_bd.2 h)) e1
  refine ⟨e3, fun _ => ?_⟩
  obtain ⟨γ₀, A₀⟩ := h.zero i
  have h3 : q.re ∈ IGBlueprint.Lib.N11_1FinRail.J := by simpa [q] using q_mem
  have h4 : q.im = 0 ∨ q.im = Hh := Or.inl (by simp [q])
  obtain ⟨γ', A'⟩ := h.rail i h3 h4
  exact order h.duo A₀ A A' e2 (h.rail_sg (k := k) i h3 h4).1 hxq hyq

/-- **Matching banks on the pieces at the gates give close initial laws in the gates.** -/
theorem cls_piece (k δ B : ℝ) (n N : ℕ) (hk : ordinary k) (hδ : 0 < δ) (hB : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ P P' : Partition n, Pr P P' N B δ → Seen P P' R →
      1 - ε ≤ af (initial k P) (initial k P') := by
  obtain ⟨c, hc, haf⟩ := exists_af n
  obtain ⟨R₁, hR₁, hloc⟩ := local_piece n (ε := ε) hδ hε
  set η := min 1 (ε / (c + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨R₂, hR₂, hvan⟩ := piece_van n (k := k) (B := B) (ε := η) hk.1 hB hη0
  refine ⟨max (R₁ + 1) R₂, by positivity, fun P P' h ha => ?_⟩
  set R := max (R₁ + 1) R₂ with hR
  have hR1 : R₁ < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  set e := Curve.const (pt 0) with he
  have hL : ∀ {Q : Partition n}, Q.valid N B δ → Law k Q e (Q.d.w.field k) (Q.d.w.mean k) := fun {Q} hQ =>
    (all.read all.conv k δ B n N hk hδ Q ⟨∅, id⟩ hQ
      ⟨MeasurableSet.empty, measurable_id, fun _ hc => absurd hc (notMem_empty _)⟩).2.2.1
  have hQd : ∀ {Q : Partition n}, Q.valid N B δ → Qd Q e = dm Q.d := fun {Q} hQ => by
    unfold Qd dm off
    rw [off_zero hQ _ subset_rfl]
  have hv := hvan R P P' N δ (le_max_right _ _) h ha
  have hVo : IsOpen (Qd P e ∩ Qd P' e) := (Qd_open h.v e).inter (Qd_open h.v' e)
  have hVg : ∀ {a : ℝ}, a ≤ 4 → rw' P '' box (cells n a) 0 Hh ⊆ Qd P e ∩ Qd P' e := fun ha =>
    subset_inter (row_Qd h.v (hL h.v) ha) (by rw [row_image h.pl ha]; exact row_Qd h.v' (hL h.v') ha)
  have hne : ∀ z ∈ H, z ≠ 0 := fun z hz h0 => by
    have h1 : (0 : ℝ) < z.im := hz
    rw [h0] at h1; exact lt_irrefl _ h1
  have hR0 : 0 < R := hR₁.trans hR1
  have hmon : ∀ {D : Set ℂ} {q : ℂ}, pc D R₁ q ⊆ pc D R q := fun {D q} =>
    connectedComponentIn_mono _ fun z hz => ⟨hz.1, lt_trans hz.2 hR1⟩
  have t1 : TrB P (Qd P e) (Qd P e ∩ Qd P' e) ε := by
    refine hloc (rw' P) (Qd P e) _ (row_gated h.v (Qd_dm e) fun i z hz => gate_Qd h.v (hL h.v).off i hz) (Qd_open h.v e)
      (Qd_H h.v e) hVo inter_subset_left (hVg (by norm_num)) (rw'_size h.v) fun i => ?_
    rw [rw'_cpt P i, hQd h.v, hQd h.v']
    refine hmon.trans ?_
    rw [← comp_eq h ha hR0 i]
    exact fun z hz => (connectedComponentIn_subset _ _ hz).1
  have t2 : TrB P (Qd P' e) (Qd P e ∩ Qd P' e) ε := by
    intro r Φ hΦ ho
    rw [row_image h.pl (by norm_num)] at hΦ
    refine hloc (rw' P') (Qd P' e) _ (row_gated h.v' (Qd_dm e) fun i z hz => gate_Qd h.v' (hL h.v').off i hz)
      (Qd_open h.v' e) (Qd_H h.v' e) hVo inter_subset_right (by rw [← row_image h.pl (by norm_num)]; exact hVg (by norm_num))
      (rw'_size h.v') (fun i => ?_) r Φ hΦ ho
    rw [rw'_cpt P' i, ← gf_congr h.pl i center_box, hQd h.v, hQd h.v']
    refine hmon.trans ?_
    rw [← comp_eq' h ha hR0 i]
    exact fun z hz => (connectedComponentIn_subset _ _ hz).1
  refine le_trans (af_final ?_) (haf P P' N B δ k e e _ _ _ _ η ε h.v h.v' h.pl (hL h.v) (hL h.v') hη0 hv t1 t2)
  have h1 : c * η ^ 2 ≤ ε := by
    have h2 : η ≤ 1 := min_le_left _ _
    have h3 : η ≤ ε / (c + 1) := min_le_right _ _
    have h4 : η ^ 2 ≤ η := by nlinarith
    calc c * η ^ 2 ≤ (c + 1) * (ε / (c + 1)) := by
          refine mul_le_mul (by linarith) (h4.trans h3) (by positivity) (by positivity)
      _ = ε := by field_simp
  linarith

end IGBlueprint.Lib.Wid.N11_3Fin
