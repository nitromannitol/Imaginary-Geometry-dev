import IGBlueprint.Lib.N11_4SdmGtc
import IGBlueprint.Lib.N11_4SdmVis
import IGBlueprint.Lib.N11_4SdmWhl
import IGBlueprint.Lib.N11_4SdmPce
import IGBlueprint.Lib.N14_1FinTrcLstMat

/-! # Node 11.4, seen twins: a cut record is read

`comp_cut`: the component of the gate, in the coordinate before and after the cut. `readCut`: the statement `ReadCut`. `seenNear`: the part `SeenNear` of the
middle of the walks. -/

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

open QuantumZipper (fwdHull fwdMap fwdMapInv logDerivFwd)

omit [Tall] in
/-- The chart after a cut. -/
theorem mp_cut {d : ChordData} (hd : d.good) {φ : SphereMap} (hφ : N10_7Fin.Zp φ) (v : Word) : Mp ⟨v, d.f ∘ φ⟩ := by
  have h1 := N14_1FinTrcLst.good_sem hd
  refine ⟨⟨_, hd.1⟩, N14_1FinTrcLst.sem_ext ⟨h1.cont.comp hφ.cont (hφ.up.closure_of_continuousOn hφ.cont), h1.injh.comp hφ.injh hφ.up, h1.up.comp hφ.up, ?_⟩, ?_⟩
  · have hv : ∀ z ∈ H, φ (pt z) = pt (localCoord φ z) ∧ localCoord φ z ∈ H := fun z hz => by
      obtain ⟨w, hw, e⟩ := hφ.up (mem_image_of_mem _ hz)
      have e1 : localCoord φ z = w := by show value (φ (pt z)) = w; rw [← e]; rfl
      rw [e1]; exact ⟨e.symm, hw⟩
    refine (h1.diff.comp hφ.diff fun z hz => (hv z hz).2).congr fun z hz => ?_
    show value (d.f (φ (pt z))) = value (d.f (pt (localCoord φ z)))
    rw [(hv z hz).1]
  · rintro _ ⟨q, hq, rfl⟩
    exact h1.up (hφ.up hq)

omit [Tall] in
theorem segE {w : Word} {a : Stage} {t : ℝ≥0} (ha : Fine w a) : cutE a t = a.segment t :=
  (N11_1FinCur.cutE_coe a t).trans (N11_1FinHit.path_cut ha.traced.generated t)

omit [Tall] in
theorem cut_cl {w : Word} {a : Stage} {T : ℝ≥0∞} (ha : Fine w a) (hT : T ≤ a.life) : (cutE a T).trace ⊆ closure half := fun q hq => by
  rcases (N11_1Rep.trace_cut ha hT q).1 hq with ⟨s, hs, rfl⟩ | ⟨-, rfl⟩
  · exact N4_5.pt_mem_closure_half (ha.traced.generated.2.1 s (hs.trans hT))
  · exact N17_2Chart.pole_mem

variable {k : ℝ} {w v : Word} {a b : Stage} {t : ℝ≥0} {T T' : ℝ≥0∞} {m m' : ℂ → ℝ}

omit [Tall] in
/-- **The component in the two coordinates.** -/
theorem comp_cut {d : ChordData} (_hd : d.good) (h : Fine w a) (hT : T ≤ a.life) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ T)
    (R : _root_.IGBlueprint.Lib.N11_4Sdm.Rest k w a t T m b T' m') {z : ℂ} (hz : z ∈ off (cutE a T)) (hzt : z ∉ fwdHull a.toDrive.realDriver t) :
    fwdMap a.toDrive.realDriver t z ∈ off (cutE b T') ∧
      fc ⟨a.reword w t, d.f ∘ a.zipChart t⟩ '' connectedComponentIn (off (cutE b T')) (fwdMap a.toDrive.realDriver t z) =
        fc d '' connectedComponentIn (off (cutE a T)) z := by
  have hW := _root_.IGBlueprint.Lib.N11_4Sdm.drv_c h
  have h0 := _root_.IGBlueprint.Lib.N11_4Sdm.drv_0 h
  have htl := ht.trans hT
  obtain ⟨hZ, -, -, hZp, -, hC⟩ := _root_.IGBlueprint.Lib.N11_4Sdm.zip_data h ht0 htl
  set W := a.toDrive.realDriver
  have hup : ∀ z ∈ H \ fwdHull W t, fwdMap W t z ∈ H := fun z hz => QuantumZipper.FwdHolo.mapsTo_fwdMap hW t.coe_nonneg hz
  have hinv : ∀ z ∈ H \ fwdHull W t, fwdMapInv W t (fwdMap W t z) = z := fun z hz => QuantumZipper.RS.fwdMapInv_fwdMap hW h0 t.coe_nonneg hz
  have hinv' : ∀ y ∈ H, fwdMap W t (fwdMapInv W t y) = y := fun y hy => QuantumZipper.RS.fwdMap_fwdMapInv hW h0 t.coe_nonneg hy
  have hinvm : ∀ y ∈ H, fwdMapInv W t y ∈ H \ fwdHull W t := fun y hy => QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW h0 t.coe_nonneg hy
  have hsum : ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ T' ↔ ((t + s : ℝ≥0) : ℝ≥0∞) ≤ T := fun s => by
    rw [R.time, ENNReal.coe_add, add_comm]
    exact ⟨fun h3 => (add_le_add h3 le_rfl).trans (tsub_add_cancel_of_le ht).le, fun h3 => ENNReal.le_sub_of_add_le_right ENNReal.coe_ne_top h3⟩
  have hoff : ∀ z ∈ H \ fwdHull W t, (z ∈ off (cutE a T) ↔ fwdMap W t z ∈ off (cutE b T')) := fun z hz => by
    rw [N11_1Rep.mem_off h hT, N11_1Rep.mem_off R.fine R.le]
    refine ⟨fun h1 => ⟨hup z hz, fun s hs e => ?_⟩, fun h1 => ⟨hz.1, fun r hr e => ?_⟩⟩
    · have h2 := R.tip s hs
      rw [e, hZp _ (hup z hz), hinv z hz] at h2
      exact h1.2 (t + s) ((hsum s).1 hs) (pt_inj h2).symm
    · rcases le_total r t with h2 | h2
      · exact (hC.subset hz).2 ⟨r, ⟨zero_le, h2⟩, e⟩
      · obtain ⟨s, rfl⟩ := exists_add_of_le h2
        have hs := (hsum s).2 hr
        have h3 := R.tip s hs
        rw [e, ← hinv z hz, ← hZp _ (hup z hz)] at h3
        exact h1.2 s hs (pt_inj (hZ.uni _ (N4_5.pt_mem_closure_half (R.fine.traced.generated.2.1 s (hs.trans R.le))) _ (mem_image_of_mem _ (hup z hz)) h3))
  have hz' : z ∈ H \ fwdHull W t := ⟨hz.1, hzt⟩
  have hzo := (hoff z hz').1 hz
  refine ⟨hzo, ?_⟩
  -- the component does not meet the hull
  have hsub : connectedComponentIn (off (cutE a T)) z ⊆ H \ fwdHull W t := by
    refine hC.absorb isPreconnected_connectedComponentIn (fun y hy => ?_) ⟨z, mem_connectedComponentIn hz, hz'⟩
    have h1 := (N11_1Rep.mem_off h hT _).1 (connectedComponentIn_subset _ _ hy)
    exact ⟨h1.1, by rintro ⟨s, hs, e⟩; exact h1.2 s ((ENNReal.coe_le_coe.2 hs.2).trans ht) e⟩
  have hd1 : DifferentiableOn ℂ (fwdMap W t) (H \ fwdHull W t) := QuantumZipper.FwdHolo.differentiableOn_fwdMap hW t.coe_nonneg
  have hd2 : DifferentiableOn ℂ (fwdMapInv W t) H := QuantumZipper.RS.differentiableOn_fwdMapInv hW h0 t.coe_nonneg
  have key : fwdMapInv W t '' connectedComponentIn (off (cutE b T')) (fwdMap W t z) = connectedComponentIn (off (cutE a T)) z := by
    apply Subset.antisymm
    · refine (isPreconnected_connectedComponentIn.image _ (hd2.continuousOn.mono ((connectedComponentIn_subset _ _).trans (off_H _)))).subset_connectedComponentIn
        ⟨_, mem_connectedComponentIn hzo, hinv z hz'⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have hyo := connectedComponentIn_subset _ _ hy
      rw [hoff _ (hinvm y hyo.1), hinv' y hyo.1]
      exact hyo
    · intro y hy
      refine ⟨fwdMap W t y, ?_, hinv y (hsub hy)⟩
      refine (isPreconnected_connectedComponentIn.image _ (hd1.continuousOn.mono hsub)).subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hz)) ?_
        (mem_image_of_mem _ hy)
      rintro _ ⟨x, hx, rfl⟩
      exact (hoff x (hsub hx)).1 (connectedComponentIn_subset _ _ hx)
  rw [← key, ← image_comp]
  refine image_congr fun y hy => ?_
  have hyo := connectedComponentIn_subset _ _ hy
  show value (d.f (a.zipChart t (pt y))) = value (d.f (pt (fwdMapInv W t y)))
  rw [hZp y hyo.1]

omit [Tall] in
/-- **A cut record is read** from the domain after the cut. -/
theorem readCut : ReadCut := by
  intro _ k δ B N P e K m hk hδ hB h hL a' t θ ha' ht0 ht' hθ hpart hgate
  obtain ⟨a, T, hf, hT, hc, hm, -⟩ := hL.run
  have ho : P.d.w.ordered := h.1.1.1
  have hcl := cut_cl hf hT
  obtain ⟨κ₀, hκ₀⟩ := exists_visit hf hT (f_cont h) hcl
  have hph : P.physical e = (cutE a T).map P.d.f := by
    rw [← hc]
    exact (N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hL.half (core_cont h) (core_closure h) (f_cont h)).symm
  rw [← hph] at hκ₀
  obtain ⟨κ', hκ'⟩ := exists_visit ha' ht' (f_cont h) (cut_cl ha' ht')
  rw [segE ha', ← hpart] at hκ'
  -- the two stages are one up to the cut
  have pre : _root_.IGBlueprint.Lib.N11_4Sdm.Pre P.d.f P.d.region P.d.w P.d.w a a' T t θ (P.physical e) κ₀ κ' :=
    { fine₀ := hf, fine := ha', le₀ := hT, le := ht', pos := ht0, th := hθ, vis₀ := hκ₀, vis := hκ'
      reg := fun z hz => mem_image_of_mem _ (mem_image_of_mem _ hz)
      inj := fun z hz z' hz' e => pt_inj (h.1.2.1.1.2.2.1.injOn (N11_4Rno.bd_region h.1 (N4_5.pt_mem_closure_half hz') (e ▸ mem_image_of_mem _ (mem_image_of_mem _ hz)))
        (mem_image_of_mem _ hz) e)
      pole := fun hh => half_ne (N11_4Rno.bd_region h.1 N17_2Chart.pole_mem hh) rfl }
  have hs := pre.same
  have ht := pre.t_le
  have htl := ht.trans hT
  have hend : ((P.physical e).part 0 θ).run 1 = P.d.f (pt (a'.η t)) := by
    rw [hpart]
    refine (N62_6Fin.finish_map' ((f_cont h).mono (segE ha' ▸ cut_cl ha' ht'))).trans (congrArg P.d.f ?_)
    have h1 := N8_2Fin.segment_raw (N4_3Start.eta_continuous ha'.traced.generated) t
    rw [h1, N4_3Rep.finish_ofRaw]
    show pt (a'.η ((t : ℝ) * ((1 : unitInterval) : ℝ)).toNNReal) = _
    rw [Icc.coe_one, mul_one, Real.toNNReal_coe]
  rw [← _root_.IGBlueprint.Lib.N11_4Sdm.reword_same hf ha' ho htl ht' fun s hs' => (hs s hs').2,
    ← _root_.IGBlueprint.Lib.N11_4Sdm.zip_same hf ha' fun s hs' => (hs s hs').2]
  rw [← _root_.IGBlueprint.Lib.N11_4Sdm.zip_same hf ha' fun s hs' => (hs s hs').2] at hgate
  obtain ⟨b, T', m', R⟩ := _root_.IGBlueprint.Lib.N11_4Sdm.exists_rest hk ho hf hT ht0 ht hm
  obtain ⟨hZ, -, hZpole, hZp, hZim, hC⟩ := _root_.IGBlueprint.Lib.N11_4Sdm.zip_data hf ht0 htl
  have hW := _root_.IGBlueprint.Lib.N11_4Sdm.drv_c hf
  have h0 := _root_.IGBlueprint.Lib.N11_4Sdm.drv_0 hf
  have hov := N4_1Gap.reword_ordered hf.traced ho htl
  -- the gate
  have hP := gp_rail h 0
  have hmiss : ∀ z ∈ tall, pt (gp P 0 z) ∉ (cutE a T).trace := fun z hz => by rw [← hc]; exact gate_miss h hL.off 0 hz
  have hgo : ∀ z ∈ box N11_1FinRail.J 0 Hh, gp P 0 z ∈ off (cutE a T) := fun z hz => ⟨gp_up h 0 hz, hmiss _ (box_tall hz)⟩
  have hcen : gp P 0 rCenter ∈ H \ fwdHull a.toDrive.realDriver t := by
    obtain ⟨q, hq, e1⟩ := hgate
    have h1 : P.place 0 rCenter = P.d.f (pt (gp P 0 rCenter)) := by
      show P.d.f (P.gate 0 rCenter) = _; rw [gate_pt h 0 (box_tall center_box)]
    rw [h1] at e1
    have h2 : a.zipChart t q = pt (gp P 0 rCenter) := h.1.2.1.1.2.2.1.injOn (hZ.up hq) (mem_image_of_mem _ (gp_up h 0 center_box)) e1
    have h3 : pt (gp P 0 rCenter) ∈ a.zipChart t '' half := ⟨q, hq, h2⟩
    rw [hZim] at h3
    obtain ⟨y, hy, e2⟩ := h3
    exact pt_inj e2 ▸ hy
  have hΩ : ∀ z ∈ box N11_1FinRail.J 0 Hh, gp P 0 z ∈ H \ fwdHull a.toDrive.realDriver t := by
    have h1 : gp P 0 '' box N11_1FinRail.J 0 Hh ⊆ H \ fwdHull a.toDrive.realDriver t := by
      refine hC.absorb ((convex_box (convex_Ioo _ _) 0 Hh).isPreconnected.image _ hP.diff.continuousOn) ?_ ⟨_, mem_image_of_mem _ center_box, hcen⟩
      rintro _ ⟨z, hz, rfl⟩
      have h2 := (N11_1Rep.mem_off hf hT _).1 (hgo z hz)
      exact ⟨h2.1, by rintro ⟨s, hs, e⟩; exact h2.2 s ((ENNReal.coe_le_coe.2 hs.2).trans ht) e⟩
    exact fun z hz => h1 (mem_image_of_mem _ hz)
  obtain ⟨p, hp, hpe, hpl, hpm, hpk⟩ := exists_gate ho hf hT ht0 ht R hP (lf_spec h 0) hΩ hmiss fun z h1 h2 => (rail_pt h 0 h1 h2).choose_spec.2.2
  have hpc : p rCenter = fwdMap a.toDrive.realDriver t (gp P 0 rCenter) := hpe center_box
  obtain ⟨hco, hcomp⟩ := comp_cut h.1 hf hT ht0 ht R (hgo _ center_box) hcen.2
  rw [← hpc] at hco hcomp
  -- the rim and the clock of the rest
  obtain ⟨Y, b', l, Bad, ht₁, G, θ₁, L, R₁, hr⟩ := rim_of hk hov R.fine R.le R.mean hco
  obtain ⟨κ, hκ⟩ := _root_.IGBlueprint.Lib.N11_4Sdm.vis_rest (b := b) (g := P.d.f ∘ a.zipChart t) hκ₀ ht R.time (congrArg P.d.f hZpole) (fun s hs' => congrArg P.d.f (R.tip s hs')) hθ
    (fun s hs' => pre.before hs') (fun s h1 h2 => pre.after h1 h2) (pre.at_cut hend) pre.one
  obtain ⟨f1, f2, f3, f4⟩ := stage_facts R.fine R.le
  have hcum : ∀ s r, 0 ≤ r → |(a.reword P.d.w t).cum s r| ≤ B := fun s r hr' => by
    rcases N10_7.reword_cum ho hov hf.traced.frozen.1 (fun i => N4_1Gap.left_img hf.traced ho htl i) (fun j => N4_1Gap.right_img hf.traced ho htl j) s hr' with e1 | ⟨r', h1, e1⟩
    · rw [e1, abs_zero]; exact hB.le
    · rw [e1]; exact (h.2.1 s).2 r' h1
  have hb : Base k B (cSide k Real.pi) (cSide k 0) ⟨a.reword P.d.w t, P.d.f ∘ a.zipChart t⟩ b T' (connectedComponentIn (off (cutE b T')) (p rCenter)) m' Y b' l Bad ht₁ G θ₁
      L R₁ p (fun z => (logDerivFwd a.toDrive.realDriver t (gp P 0 z)).im + lf P 0 z) κ ((P.physical e).part θ 1) (gf P 0) (Ei k P m 0) :=
    { good := mp_cut h.1 hZ _, rim := hr, comp := rfl, inj := f1, cut := N11_1Rep.pt_mem_cut R.fine R.le, clo := cut_cl R.fine R.le, zero := f2
      fin := hr.fin R.fine R.le, thin := f3, dense := f4, cum := hcum
      rail := hp, lft := hpl, miss := hpm, mark := hpk
      phys := fun z hz => by
        rw [gf_eq h 0 (box_tall hz)]
        show value (P.d.f (pt (gp P 0 z))) = value (P.d.f (a.zipChart t (pt (p z))))
        rw [hpe hz, Function.comp_apply, hZp _ (QuantumZipper.FwdHolo.mapsTo_fwdMap hW t.coe_nonneg (hΩ z hz)),
          QuantumZipper.RS.fwdMapInv_fwdMap hW h0 t.coe_nonneg (hΩ z hz)]
      mean := fun z hz => by
        show m (gp P 0 z) - chi k * lf P 0 z = _
        rw [R.eq _ (hgo z hz) (hΩ z hz).2, hpe hz, Function.comp_apply]; ring
      vis := hκ }
  obtain ⟨A, hA⟩ := hb.exists_rdr
  refine ⟨A, ?_⟩
  rw [hA, hcomp, fc_comp h.1 (off_H _) (hgo _ center_box), Qd, hc, gf_eq h 0 (box_tall center_box)]

omit [Tall] in
/-- **Seen twins have close laws.** -/
theorem _root_.IGBlueprint.Lib.N11_4Sdm.seenNear : _root_.IGBlueprint.Lib.N11_4Sdm.SeenNear :=
  seenNear_of readWhole readCut _root_.IGBlueprint.Lib.N11_4Sdm.pieceStep

end IGBlueprint.Lib.Wid.N11_4Sdm
