import IGBlueprint.Lib.N11_3FinClsB
import IGBlueprint.Lib.N11_3WidCls
import IGBlueprint.Lib.N11_1WidRTop

/-! # Node 11.3 for wider gates: matching banks near the gates give close initial laws in the gates, the end

`cls`: the version of `N11_1Rep.near` for the empty record. It needs only `ChordData.agrees`, not the lift on the whole
window. -/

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

theorem heights_of (h : P.valid N B δ) (h' : P'.valid N B δ) {x y : ℝ} (hx : x ∉ P.d.w.marks) (hy : y ∉ P'.d.w.marks)
    (hs : P.d.sameReading P'.d (realPt x) (realPt y)) :
    Sg x y ∧ P.d.w.heights k x = P'.d.w.heights k y := by
  rcases hs with ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨t, x', hx', y', hy', e1, e2, e3⟩
  · exact absurd hs (OnePoint.coe_ne_infty _)
  · have h0 : x = 0 := realPt_inj (hs.trans (by simp [realPt]))
    exact absurd (h0 ▸ mem_insert _ _) hx
  · rw [realPt_inj e1, realPt_inj e2]
    refine ⟨Sg.of_ray hx' hy', ?_⟩
    rw [N42_1Fin.heights_cum h.1.1.1 hx' (by rwa [← realPt_inj e1]),
      N42_1Fin.heights_cum h'.1.1.1 hy' (by rwa [← realPt_inj e2]), e3]

theorem Pr.rails (h : Pr P P' N B δ) (i : Fin n) : Rails (gp P i) (gp P' i) (bd P.d.w) (bd P'.d.w)
    (P.d.w.heights k) (P'.d.w.heights k) (chi k) where
  good p h1 h2 := by
    obtain ⟨s, a1, a2, a3⟩ := rail_pt h.v i h1 h2
    obtain ⟨s', a1', a2', a3'⟩ := rail_pt h.v' i h1 h2
    exact ⟨fun h => a3 (mem_bd.1 h), fun h => a3' (mem_bd.1 h), (h.rail_sg i h1 h2).2⟩
  top _ x hx := by
    obtain ⟨γ₀, A₀⟩ := h.zero i
    have h1 : ((x : ℂ) + iH).re ∈ J := by simpa using hx
    have h2 : ((x : ℂ) + iH).im = 0 ∨ ((x : ℂ) + iH).im = Hh := Or.inr (by simp)
    have h3 : q.re ∈ J := by simpa [q] using q_mem
    have h4 : q.im = 0 ∨ q.im = Hh := Or.inl (by simp [q])
    obtain ⟨γ, A⟩ := h.rail i h1 h2
    obtain ⟨γ', A'⟩ := h.rail i h3 h4
    have hne : (x : ℂ) + iH ≠ q := fun e => by
      have := congrArg Complex.im e
      simp [q, Hh_pos.ne'] at this
    exact order h.duo A₀ A A' (h.rail_sg (k := k) i h1 h2).1 (h.rail_sg (k := k) i h3 h4).1
      (rail_ne_q (gp_rail h.v i) h1 h2 hne) (rail_ne_q (gp_rail h.v' i) h1 h2 hne)

/-- **The difference of the initial means is small in the gates.** -/
theorem cls_van (n : ℕ) {k B ε : ℝ} (hk : 0 < k) (hB : 0 < B) (hε : 0 < ε) : ∃ R₀ : ℝ, 0 < R₀ ∧
    ∀ (R : ℝ) (P P' : Partition n) (N : ℕ) (δ : ℝ), R₀ ≤ R → Pr P P' N B δ → P.d.agrees P'.d (P.nearby R) →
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
  have hinn : ∀ z ∈ inn η, z ∈ box J 0 Hh := fun z hz => inn_box hη hη1 hz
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
  have hnV : p ∉ Vb P P' i R := fun hpV => by
    have h1 : connectedComponentIn (Vb P P' i R) p = O := by
      have h2 : (connectedComponentIn (Vb P P' i R) p ∩ O).Nonempty :=
        mem_closure_iff.1 (frontier_subset_closure hp) _ hVo.connectedComponentIn (mem_connectedComponentIn hpV)
      obtain ⟨z, hz1, hz2⟩ := h2
      rw [connectedComponentIn_eq hz1, ← connectedComponentIn_eq hz2]
    have h2 : p ∈ O := h1 ▸ mem_connectedComponentIn hpV
    rw [hOo.frontier_eq] at hp
    exact hp.2 h2
  have hbd := band_dm h ha.1 i hp0 hpl
  have h1 : p ∉ dm P.d := fun h1 => hnV ⟨⟨h1, hbd.1 h1⟩, hpl⟩
  refine ⟨h1, fun h2 => h1 (hbd.2 h2), fun 𝒰 h𝒰 x y hx hy hxb hyb hxq hyq => ?_⟩
  obtain ⟨e1, γ, A⟩ := acc_band h ha i hR0 hp0 hpl 𝒰 h𝒰 hx hy
  obtain ⟨e2, e3⟩ := heights_of (k := k) h.v h.v' (fun h => hxb (mem_bd.2 h)) (fun h => hyb (mem_bd.2 h)) e1
  refine ⟨e3, fun _ => ?_⟩
  obtain ⟨γ₀, A₀⟩ := h.zero i
  have h3 : q.re ∈ J := by simpa [q] using q_mem
  have h4 : q.im = 0 ∨ q.im = Hh := Or.inl (by simp [q])
  obtain ⟨γ', A'⟩ := h.rail i h3 h4
  exact order h.duo A₀ A A' e2 (h.rail_sg (k := k) i h3 h4).1 hxq hyq

/-- **Matching banks near the gates give close initial laws in the gates.** -/
theorem cls (k δ B : ℝ) (n N : ℕ) (hk : ordinary k) (hδ : 0 < δ) (hB : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ P P' : Partition n, Pr P P' N B δ → P.d.agrees P'.d (P.nearby R) →
      1 - ε ≤ af (initial k P) (initial k P') := by
  obtain ⟨c, hc, haf⟩ := exists_af n
  obtain ⟨R₁, hR₁, hloc⟩ := exists_local n (ε := ε) hδ hε
  set η := min 1 (ε / (c + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨R₂, hR₂, hvan⟩ := cls_van n (k := k) (B := B) (ε := η) hk.1 hB hη0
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
  have hsw : ∀ (i : Fin n) (z : ℂ), z ∈ H → |Real.log ‖z‖ - Real.log ‖gf P i rCenter‖| ≤ R₁ →
      (z ∈ Qd P e ↔ z ∈ Qd P' e) := fun i z hz hl => by
    rw [hQd h.v, hQd h.v']
    exact band_dm h ha.1 i (hne z hz) (hl.trans_lt hR1)
  have t1 : TrB P (Qd P e) (Qd P e ∩ Qd P' e) ε := by
    refine hloc (rw' P) (Qd P e) _ (row_gated h.v (Qd_dm e) fun i z hz => gate_Qd h.v (hL h.v).off i hz) (Qd_open h.v e)
      (Qd_H h.v e) hVo inter_subset_left (hVg (by norm_num)) (rw'_size h.v) fun i z hz hl => ?_
    rw [rw'_cpt P i] at hl
    exact ⟨hz, (hsw i z (Qd_H h.v e hz) hl).1 hz⟩
  have t2 : TrB P (Qd P' e) (Qd P e ∩ Qd P' e) ε := by
    intro r Φ hΦ ho
    rw [row_image h.pl (by norm_num)] at hΦ
    refine hloc (rw' P') (Qd P' e) _ (row_gated h.v' (Qd_dm e) fun i z hz => gate_Qd h.v' (hL h.v').off i hz)
      (Qd_open h.v' e) (Qd_H h.v' e) hVo inter_subset_right (by rw [← row_image h.pl (by norm_num)]; exact hVg (by norm_num))
      (rw'_size h.v') (fun i z hz hl => ?_) r Φ hΦ ho
    rw [rw'_cpt P' i, ← gf_congr h.pl i center_box] at hl
    exact ⟨(hsw i z (Qd_H h.v' e hz) hl).2 hz, hz⟩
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
