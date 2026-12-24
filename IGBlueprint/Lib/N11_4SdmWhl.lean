import IGBlueprint.Lib.N11_4SdmCor
import IGBlueprint.Lib.N11_4SdmRed
import IGBlueprint.Lib.N11_4RnfTop
import IGBlueprint.Lib.N11_4SdmOrd

/-! # Node 11.4, seen twins: the whole record is read

`rim_of`: the rim of a component with the constants of the two sides. `readWhole`: the statement `ReadWhole`. -/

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

variable {k δ B : ℝ} {N : ℕ} {P : Partition 1} {e : Curve} {K : Measure HField} {m : ℂ → ℝ} {w : Word} {a : Stage} {T : ℝ≥0∞}

omit [Tall] in
/-- The empty record, for an ordered word (`N11_4Rno.rim_zero`). -/
theorem rim_zero_ord (hk : ordinary k) (hw : w.ordered) (ha : Fine w a) {m : ℂ → ℝ} (hm : Mean k w a 0 m) (cL cR : ℝ) :
    ∃ Y b l Bad ht G θ L R, Rim k cL cR w a 0 H m Y b l Bad ht G θ L R := by
  have hoff : off (cutE a 0) = H := by
    ext z
    rw [mem_off ha zero_le]
    refine ⟨fun h => h.1, fun h => ⟨h, fun t ht e => ?_⟩⟩
    have h1 : t = 0 := by simpa using ht
    rw [h1, ha.traced.generated.1.1] at e
    exact lt_irrefl (0 : ℝ) (by have : 0 < z.im := h; rwa [← e] at this)
  have h0 : ∀ r : ℝ, realPt r ∈ (cutE a 0).trace ↔ r = 0 := fun r => by
    rw [show realPt r = pt (r : ℂ) from rfl, pt_mem_cut ha zero_le]
    constructor
    · rintro ⟨t, h1, h2⟩
      have h3 : t = 0 := by simpa using h1
      rw [h3, ha.traced.generated.1.1] at h2
      exact_mod_cast h2.symm
    · rintro rfl
      exact ⟨0, by simp, by rw [ha.traced.generated.1.1]; simp⟩
  have hinv : ∀ ζ ∈ H, invFunOn id H ζ = ζ := fun ζ hζ => invFunOn_eq (f := id) ⟨ζ, hζ, rfl⟩
  obtain ⟨-, -, hms⟩ := N4_1.mean_spec' k w
  have hGl : ∀ x : ℝ, Tendsto (fun ζ => pt (invFunOn id H ζ)) (𝓝[H] (x : ℂ)) (𝓝 (realPt x)) := fun x => by
    refine ((pt_open.continuous.continuousAt.tendsto (x := (x : ℂ))).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    rw [hinv ζ hζ]
  refine ⟨id, w.mean k, fun _ => 0, insert 0 (marks_fin w).toFinset, w.heights k, realPt, fun _ => 0, ∅, ∅,
    ⟨differentiableOn_id, bijOn_id _, fun B hB => ⟨(N11_1Rep.word_dat hk.1 hw hB).harm, (N11_1Rep.word_dat hk.1 hw hB).le, fun x hx => hms x fun h =>
      hx (Finset.mem_insert_of_mem ((marks_fin w).mem_toFinset.2 h))⟩, ⟨continuousOn_const, fun z _ => ?_⟩, fun z hz => ?_, fun x _ _ => ?_⟩,
    hGl, ⟨pole, ?_⟩, fun x hx _ _ => ⟨x, rfl, fun h => hx (Finset.mem_insert_of_mem ((marks_fin w).mem_toFinset.2 h)), fun h =>
      hx (Finset.mem_insert.2 (Or.inl ((h0 x).1 h))), rfl⟩, by simp, fun x y hxy h => ?_, by simp, by simp, fun x hx r hr => ?_, isOpen_empty, isOpen_empty,
    by simp, by simp, by simp, fun x _ y _ _ _ r r' hr hr' hxy => ?_, by simp, by simp⟩
  · rw [deriv_id]
    exact ⟨one_ne_zero, by simp [cis]⟩
  · rw [hm.at_zero ha (hoff ▸ hz)]; simp
  · exact ⟨tendsto_const_nhds, 1, one_pos, inter_subset_right, id, differentiableOn_id, injOn_id _, fun _ _ => rfl, fun t _ => Complex.ofReal_im t⟩
  · have h1 : Tendsto (fun ζ : ℂ => pt ζ) (cocompact ℂ) (𝓝 pole) := by
      rw [← coclosedCompact_eq_cocompact]; exact OnePoint.tendsto_coe_infty
    refine (h1.mono_left inf_le_left).congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with ζ hζ
    rw [hinv ζ hζ]
  · obtain ⟨z, hz⟩ := nonempty_Ioo.2 hxy
    exact absurd (h.elim (fun h => h hz) fun h => h hz) (notMem_empty z)
  · have e : x = r := by have := pt_inj (show pt (x : ℂ) = pt (r : ℂ) from hr); exact_mod_cast this
    subst e
    rcases Finset.mem_insert.1 hx with h | h
    · exact Or.inr ((h0 x).2 h)
    · exact Or.inl ((marks_fin w).mem_toFinset.1 h)
  · have e : x = r := by have := pt_inj (show pt (x : ℂ) = pt (r : ℂ) from hr); exact_mod_cast this
    have e' : y = r' := by have := pt_inj (show pt (y : ℂ) = pt (r' : ℂ) from hr'); exact_mod_cast this
    rwa [← e, ← e']

omit [Tall] in
/-- **The rim, with the constants of the two sides.** -/
theorem rim_of (hk : ordinary k) (hw : w.ordered) (ha : Fine w a) (hT : T ≤ a.life) (hm : N11_1Rep.Mean k w a T m) {z₀ : ℂ} (hz₀ : z₀ ∈ off (cutE a T)) :
    ∃ Y b l Bad h G θ L R, Rim k (cSide k Real.pi) (cSide k 0) w a T (connectedComponentIn (off (cutE a T)) z₀) m Y b l Bad h G θ L R := by
  have h1 := N11_4Rns.standStep
  have h2 := N11_4Rnf.flowStep
  have h3 := N11_4Rnh.shoreStep
  have hO : IsOpen (connectedComponentIn (off (cutE a T)) z₀) := (isOpen_ofc _).connectedComponentIn
  have hH : connectedComponentIn (off (cutE a T)) z₀ ⊆ H := (connectedComponentIn_subset _ _).trans (off_H _)
  rcases eq_zero_or_pos T with rfl | hT0
  · have hoff : off (cutE a 0) = H := by
      ext z
      rw [mem_off ha zero_le]
      refine ⟨fun h => h.1, fun h => ⟨h, fun t ht e => ?_⟩⟩
      have h1 : t = 0 := by simpa using ht
      rw [h1, ha.traced.generated.1.1] at e
      exact lt_irrefl (0 : ℝ) (by have : 0 < z.im := h; rwa [← e] at this)
    have hc : connectedComponentIn (off (cutE a 0)) z₀ = H := by
      rw [hoff] at hz₀ ⊢
      exact (convex_halfSpace_im_gt 0).isPreconnected.connectedComponentIn hz₀
    rw [hc]
    exact rim_zero_ord hk hw ha hm _ _
  · obtain ⟨τ, Y, b, l, Bad, bv, v, c, hP⟩ := N11_1Rep.Ord.exists_piece N11_1Rep.Ord.frames N11_1Rep.Ord.values hk hw ha hT0 hT hz₀
    have hS : N11_4Rno.Site w a T τ (connectedComponentIn (off (cutE a T)) z₀) Y l v c := ⟨ha, hT, hO, hH, hP.last, hP.frame, h1,
      h2 w a T τ _ Y l v c ha hT0 hT ⟨z₀, hz₀, rfl⟩ hP.last hP.frame, h3 h1 h2 w a T τ _ Y l v c ha hT0 hT ⟨z₀, hz₀, rfl⟩ hP.last hP.frame⟩
    exact hS.rim hw ⟨z₀, hz₀, rfl⟩ hT0 hm hP

omit [Tall] in
/-- The chart of a chord carries components to components. -/
theorem fc_comp {d : ChordData} (hd : d.good) {S : Set ℂ} (hS : S ⊆ H) {z : ℂ} (hz : z ∈ S) :
    fc d '' connectedComponentIn S z = connectedComponentIn (fc d '' S) (fc d z) := by
  have hsub := connectedComponentIn_subset S z
  apply Subset.antisymm
  · exact (isPreconnected_connectedComponentIn.image _ ((fc_diff hd).continuousOn.mono (hsub.trans hS))).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hz)) (image_mono hsub)
  · intro x hx
    have h0 := connectedComponentIn_subset (fc d '' S) (fc d z)
    have h1 : IsPreconnected (nc d '' connectedComponentIn (fc d '' S) (fc d z)) := isPreconnected_connectedComponentIn.image _
      ((nc_cht hd).diff.continuousOn.mono (h0.trans (image_mono hS)))
    have h2 := h1.subset_connectedComponentIn (F := S) (x := z) ⟨_, mem_connectedComponentIn (mem_image_of_mem _ hz), nc_fc hd (hS hz)⟩ (by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨u, hu, rfl⟩ := h0 hy
      rwa [nc_fc hd (hS hu)])
    exact ⟨_, h2 (mem_image_of_mem _ hx), fc_nc (image_mono hS (h0 hx))⟩

omit [Tall] in
theorem trace_life (ha : Fine w a) (hT : T ≤ a.life) (z : ℝ) (h : realPt z ∈ (cutE a T).trace) : realPt z ∈ a.path.trace := by
  rw [← N11_1FinCur.cutE_life ha.traced.generated]
  obtain ⟨t, h1, h2⟩ := (N11_1Rep.pt_mem_cut ha hT _).1 h
  exact (N11_1Rep.pt_mem_cut ha le_rfl _).2 ⟨t, h1.trans hT, h2⟩

omit [Tall] in
/-- What a fine stage gives for the path. -/
theorem stage_facts (ha : Fine w a) (hT : T ≤ a.life) : InjOn a.η {s | (s : ℝ≥0∞) < T} ∧ pt 0 ∈ (cutE a T).trace ∧
    (∀ x y : ℝ, x < y → ∃ z ∈ Icc x y, realPt z ∉ (cutE a T).trace) ∧
      ∀ s t : ℝ≥0, s < t → (t : ℝ≥0∞) ≤ T → ∃ u, s < u ∧ u < t ∧ 0 < (a.η u).im := by
  refine ⟨ha.simple.1.mono fun s (hs : (s : ℝ≥0∞) < T) => hs.trans_le hT, (N11_1Rep.pt_mem_cut ha hT _).2 ⟨0, by simp, ha.traced.generated.1.1⟩,
    fun x y hxy => ?_, fun s t hst ht => N7_3Fin.interior_time' ha.traced.generated ha.traced.frozen.1 ha.traced.zero hst (ht.trans hT)⟩
  obtain ⟨z, hz, h1⟩ := N7_3Fin.path_thin ha.traced.generated ha.traced.frozen.1 ha.traced.zero ha.simple x y hxy
  exact ⟨z, hz, fun h2 => h1 (trace_life ha hT z h2)⟩

omit [Tall] in
/-- **The whole record is read.** -/
theorem readWhole : ReadWhole := by
  intro _ k δ B N P e K m hk hδ hB h hL
  obtain ⟨a, T, hf, hT, hc, hm, -⟩ := hL.run
  have hR0 := gp_rail h 0
  have hmiss : ∀ z ∈ tall, pt (gp P 0 z) ∉ (cutE a T).trace := fun z hz => by rw [← hc]; exact gate_miss h hL.off 0 hz
  have hgo : gp P 0 rCenter ∈ off (cutE a T) := ⟨gp_up h 0 center_box, hmiss _ (box_tall center_box)⟩
  obtain ⟨Y, b, l, Bad, ht, G, θ, L, R, hr⟩ := rim_of hk h.1.1.1 hf hT hm hgo
  have hcl : (cutE a T).trace ⊆ closure half := by
    rw [← hc, trace_core h hL.half]
    rintro _ ⟨u, hu, rfl⟩
    exact core_closure h (hL.half hu)
  obtain ⟨κ, hκ⟩ := exists_visit hf hT (f_cont h) hcl
  have hph : P.physical e = (cutE a T).map P.d.f := by
    rw [← hc]
    exact (N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hL.half (core_cont h) (core_closure h) (f_cont h)).symm
  obtain ⟨f1, f2, f3, f4⟩ := stage_facts hf hT
  have hb : Base k B (cSide k Real.pi) (cSide k 0) P.d a T (connectedComponentIn (off (cutE a T)) (gp P 0 rCenter)) m Y b l Bad ht G θ L R (gp P 0) (lf P 0) κ
      (P.physical e) (gf P 0) (Ei k P m 0) :=
    { good := ⟨⟨_, h.1.1⟩, h.1.2.1, h.1.2.2⟩, rim := hr, comp := rfl, inj := f1, cut := N11_1Rep.pt_mem_cut hf hT, clo := hcl, zero := f2, fin := hr.fin hf hT, thin := f3, dense := f4
      cum := fun s r hr => (h.2.1 s).2 r hr
      rail := hR0, lft := lf_spec h 0, miss := hmiss
      mark := fun z h1 h2 => (rail_pt h 0 h1 h2).choose_spec.2.2
      phys := fun z hz => gf_eq h 0 (box_tall hz), mean := fun _ _ => rfl, vis := hph ▸ hκ }
  obtain ⟨A, hA⟩ := hb.exists_rdr
  refine ⟨A, ?_⟩
  rw [hA, fc_comp h.1 (off_H _) hgo, Qd, hc, gf_eq h 0 (box_tall center_box)]

end IGBlueprint.Lib.Wid.N11_4Sdm
