import IGBlueprint.Lib.N11_4RnoCon
import IGBlueprint.Lib.N11_1WidRNear

/-! # Node 11.4: `NearOrd` from the boundary of the components off a record

`nearOrd_of`: P1 of the middle of the redrawn chord from `RimStep`. -/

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

variable {n : ℕ} {P P' : Partition n} {N : ℕ} {B δ k R : ℝ}

variable {e e' : Curve} {i : Fin n} {m m' : ℂ → ℝ} {cL cR : ℝ}

namespace Tw

variable (t : Tw P P' e e' i N B δ R)

include t

/-- A seat is in the closure of the window, in the coordinate of the word. -/
theorem seat_cl (A : Pk k cL cR P e i m) {p : ℂ} (h1 : p.re ∈ N11_1FinRail.J) (h2 : p.im = 0 ∨ p.im = Hh) {V : Set ℂ} (b1 : V ⊆ box N11_1FinRail.J 0 Hh)
    (b2 : IsPreconnected V) (b3 : rCenter ∈ V) (b4 : p ∈ closure V) (b5 : ∀ z ∈ V, |Real.log ‖gf P i z‖ - Real.log ‖gf P i rCenter‖| < R) :
    ((gp P i p).re : ℂ) ∈ closure (nc P.d '' Ob P e i R) := by
  have e2 : gp P i p = (((gp P i p).re : ℝ) : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact (gp_rail t.v i).real p h1 h2)
  rw [← e2]
  refine closure_mono ?_ (((gp_rail t.v i).cont p (rail_tall h1 h2)).mono (b1.trans box_tall)|>.mem_closure_image b4)
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨gf P i z, ?_, nc_gf t.v i (b1 hz)⟩
  refine (b2.image _ ((gf_diff t.v i).continuousOn.mono b1)).subset_connectedComponentIn ⟨_, b3, rfl⟩ ?_ (mem_image_of_mem _ hz)
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨A.Q_Qd ((A.gt t.v).maps (b1 hw)), b5 w hw⟩

/-- **The rails in the two charts.** -/
theorem rails (A : Pk k cL cR P e i m) (A' : Pk k cL cR P' e' i m') : Rails A.Pt A'.Pt A.Bad A'.Bad A.ht A'.ht (chi k) where
  good p h1 h2 := by
    obtain ⟨-, d2, -, d4⟩ := A.rail_free t.v h1 h2
    obtain ⟨-, d2', -, d4'⟩ := A'.rail_free t.v' h1 h2
    exact ⟨d2, d2', by rw [d4, d4', (t.rail_all h1 h2).2]⟩
  top _ x hx := by
    have h1 : ((x : ℂ) + iH).re ∈ N11_1FinRail.J := by simpa using hx
    have h2 : ((x : ℂ) + iH).im = Hh := by simp
    have hne : (x : ℂ) + iH ≠ q := fun e => by
      have := congrArg Complex.im e
      rw [h2, q_rail.2] at this
      exact Hh_pos.ne' this
    obtain ⟨d1, d2, d3, -⟩ := A.rail_free t.v h1 (Or.inr h2)
    obtain ⟨d1', d2', d3', -⟩ := A'.rail_free t.v' h1 (Or.inr h2)
    obtain ⟨f1, f2, f3, -⟩ := A.rail_free t.v q_rail.1 (Or.inl q_rail.2)
    obtain ⟨f1', f2', f3', -⟩ := A'.rail_free t.v' q_rail.1 (Or.inl q_rail.2)
    rw [(A.free_iff d2 f2 d3 f3 d1 f1 (rail_ne_q A.rail h1 (Or.inr h2) hne)).1,
      (A'.free_iff d2' f2' d3' f3' d1' f1' (rail_ne_q A'.rail h1 (Or.inr h2) hne)).1]
    obtain ⟨p, a1, a2, ⟨R₁, a3, a4⟩, V, b1, b2, b3, b4, b5⟩ := t.seat 0 (Or.inl rfl)
    obtain ⟨r, a1', a2', ⟨R₁', a3', a4'⟩, V', b1', b2', b3', b4', b5'⟩ := t.seat Hh (Or.inr rfl)
    have hZ := t.seat_Zi a3 a4
    have hZ' := t.seat_Zi a3' a4'
    obtain ⟨-, -, c3⟩ := t.rail_match (k := k) a1 (Or.inl a2) hZ
    obtain ⟨-, -, c3'⟩ := t.rail_match (k := k) a1' (Or.inr a2') hZ'
    rw [top_rail t.v i q_rail.1 q_rail.2 a1 a2 h1 h2 a1' a2', top_rail t.v' i q_rail.1 q_rail.2 a1 a2 h1 h2 a1' a2']
    have hp0 : ∀ p : ℂ, p.re ∈ N11_1FinRail.J → (p.im = 0 ∨ p.im = Hh) → P.place i p = P.d.f (realPt (gp P i p).re) := fun p h1 h2 => by
      obtain ⟨s, -, a2, -⟩ := rail_pt t.v i h1 h2
      rw [← a2]; rfl
    exact t.ord_iff A (by rw [← hp0 r a1' (Or.inr a2')]; exact hZ') (t.seat_cl A a1' (Or.inr a2') b1' b2' b3' b4' b5') c3'
      (by rw [← hp0 p a1 (Or.inl a2)]; exact hZ) (t.seat_cl A a1 (Or.inl a2) b1 b2 b3 b4 b5) c3 (rail_ne' t.v i a1 a2 a1' a2')

/-- **The match on the rim of the window.** -/
theorem all_match (A : Pk k cL cR P e i m) (A' : Pk k cL cR P' e' i m') {p : ℂ} (hp : p ∈ frontier (Ob P e i R))
    (hl : |Real.log ‖p‖ - Real.log ‖gf P i rCenter‖| < R) :
    p ∉ A.Q ∧ p ∉ A'.Q ∧ Match (Ob P e i R) A.M A'.M A.Pt A'.Pt (chi k) A.Bad A'.Bad A.ht A'.ht p := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := t.front A hp hl
  refine ⟨fun h => h1 (A.Q_Qd h), fun h => h2 (A'.Q_Qd h), fun 𝒰 h𝒰 x y hx hy hxb hyb hxq hyq => ?_⟩
  obtain ⟨c1, c2⟩ := t.all_case A A' hl h0 h𝒰 hx hy hxb hyb hxq hyq
  exact ⟨c1, fun _ => c2⟩

end Tw

/-- The mean in the gate, read in the chart. -/
theorem mn_eq (h : P.valid N B δ) (A : Pk k cL cR P e i m) {z : ℂ} (hz : z ∈ box N11_1FinRail.J 0 Hh) :
    mn (chi k) A.Pt A.b (fun z => A.l (gp P i z) + lf P i z) z = Ei k P m i z := by
  have h1 : m (gp P i z) = A.b (A.Y (gp P i z)) - chi k * A.l (gp P i z) := A.rm.side.eq _ (A.gp_S h hz)
  unfold Ei
  rw [h1]
  show A.b (A.Pt z) - chi k * (A.l (gp P i z) + lf P i z) = _
  rw [A.ext hz, Function.comp_apply]; ring

theorem van_congr {η : ℝ} {u v : ℂ → ℝ} (hu : Van η u) (h : ∀ z ∈ box N11_1FinRail.J 0 Hh, u z = v z) : Van η v := by
  have hbo : IsOpen (box N11_1FinRail.J 0 Hh) := isOpen_box isOpen_J 0 Hh
  refine ⟨fun z hz => ?_, fun z hz => by rw [← h z (mb_J hz)]; exact hu.le z hz, fun p hp hp' => ?_⟩
  · have e1 : u =ᶠ[𝓝 z] v := by filter_upwards [hbo.mem_nhds (mb_J hz)] with w hw using h w hw
    exact (harmonicAt_congr_nhds e1).1 (hu.harm z hz)
  · refine (hu.rail p hp hp').congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using h z (mb_J hz)

/-- **The difference of the means is small in the gates.** -/
theorem ord_van {k B ε : ℝ} (hk : 0 < k) (hB : 0 < B) (hε : 0 < ε) (cL cR : ℝ) : ∃ R₀ : ℝ, 0 < R₀ ∧
    ∀ (n : ℕ) (R : ℝ) (P P' : Partition n) (N : ℕ) (δ : ℝ) (e e' : Curve) (m m' : ℂ → ℝ) (i : Fin n), R₀ ≤ R → Tw P P' e e' i N B δ R →
      Pk k cL cR P e i m → Pk k cL cR P' e' i m' → Van ε fun z => Ei k P m i z - Ei k P' m' i z := by
  have hlam : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk)
  obtain ⟨η, hη, hη1, τ, hτ, R₁, hR₁, hcl⟩ := mn_close (chi k) (B := lam k * (1 + B)) (by positivity) hε
  obtain ⟨M, hM, hlev⟩ := exists_levels hη hη1
  refine ⟨max R₁ M, by positivity, fun n R P P' N δ e e' m m' i hR t A A' => ?_⟩
  have hRR : R₁ ≤ R := (le_max_left _ _).trans hR
  have hRM : M ≤ R := (le_max_right _ _).trans hR
  have hinn : ∀ z ∈ inn η, z ∈ box N11_1FinRail.J 0 Hh := fun z hz => inn_box hη hη1 hz
  have hct := ct_inn (η := η) hη1
  have hFO : gf P i '' inn η ⊆ Ob P e i R := by
    refine ((inn_convex η).isPreconnected.image _ ((gf_diff t.v i).continuousOn.mono hinn)).subset_connectedComponentIn
      ⟨_, hct, by rw [ct_center]⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    have h1 := hlev (gf P i) (dm P.d) (gate_gt t.v i).gated (dm_H t.v.1) z hz
    rw [ct_center] at h1
    exact ⟨A.Q_Qd ((A.gt t.v).maps (hinn z hz)), h1.trans_le hRM⟩
  have hg' : Gt A'.Q A'.M (gf P i) A'.Pt := by
    have h1 := A'.gt t.v'
    refine ⟨h1.ch, fun z hz => ?_, gf_diff t.v i, fun z hz => ?_, h1.rail⟩
    · rw [gf_congr t.pl i hz]; exact h1.maps hz
    · rw [gf_congr t.pl i hz]; exact h1.eq z hz
  have key := hcl A.Q A'.Q A.M A'.M (gf P i) A.Pt A'.Pt (fun z => A.l (gp P i z) + lf P i z) (fun z => A'.l (gp P' i z) + lf P' i z)
    A.b A'.b A.Bad A'.Bad A.ht A'.ht (Ob P e i R) R 0 (A.gt t.v) hg' A.lft A'.lft
    (A.rm.side.dat B fun s r hr => (t.v.2.1 s).2 r hr) (A'.rm.side.dat B fun s r hr => (t.v'.2.1 s).2 r hr)
    (A.Q_dm.trans (dm_H t.v.1)) (t.rails A A') t.ob_open (fun z hz => ⟨t.ob_Q A hz, t.ob_Q' A' hz⟩) hRR
    (fun z hz => by rw [ct_center]; exact (Tw.ob_ub hz).2) hFO (fun z _ => harmonicAt_const (0 : ℝ))
    (fun _ _ => le_rfl) (fun _ _ => hτ.le) fun p hp hpl => Or.inr (t.all_match A A' hp (by rwa [ct_center] at hpl))
  refine van_congr key fun z hz => ?_
  show mn _ _ _ _ z - mn _ _ _ _ z = _
  rw [mn_eq t.v A hz, mn_eq t.v' A' hz]

omit [Tall] in
/-- **P1 from the boundary of the components off a record.** -/
theorem nearOrd_of (hS : RimStep) : NearOrd := by
  intro hTall k δ B n N hk hδ hB ε hε
  obtain ⟨cL, cR, hRim⟩ := hS k hk
  obtain ⟨c, hc, haf⟩ := exists_af n
  obtain ⟨R₁, hR₁, hloc⟩ := exists_local n (ε := ε) hδ hε
  set η := min 1 (ε / (c + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨R₂, hR₂, hvan⟩ := ord_van (k := k) (B := B) (ε := η) hk.1 hB hη0 cL cR
  obtain ⟨R₃, hR₃, hseat⟩ := exists_seats n
  refine ⟨max (max (R₁ + 1) R₂) (R₃ + 1), by positivity, fun P P' h h' e e' ht K K' m m' hL hL' => ?_⟩
  set R := max (max (R₁ + 1) R₂) (R₃ + 1) with hR
  have hR1 : R₁ < R := lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_left _ _))
  have hR3 : R₃ < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hpl := ht.place
  have tw : ∀ i, Tw P P' e e' i N B δ R := fun i => by
    have hsub := Zi_nearby P i R
    refine ⟨h, h', hpl, ⟨?_, fun u hu hz => ht.agree.2.1 u hu (hsub hz), fun u hu hz => ht.agree.2.2 u hu (hsub hz)⟩, ht.order i, ht.arc i,
      hL.half, hL'.half, by positivity, fun s hs => ?_⟩
    · have h1 := ht.agree.1
      ext x
      constructor
      · rintro ⟨a, b⟩; exact ⟨(h1.subset ⟨a, hsub b⟩).1, b⟩
      · rintro ⟨a, b⟩; exact ⟨(h1.superset ⟨a, hsub b⟩).1, b⟩
    · obtain ⟨p, a1, a2, a3, V, b1, b2, b3, b4, b5⟩ := hseat P N B δ h i s hs
      exact ⟨p, a1, a2, ⟨R₃, hR3, a3⟩, V, b1, b2, b3, b4, fun z hz => (b5 z hz).trans hR3⟩
  have hv : ∀ i, Van η fun z => Ei k P m i z - Ei k P' m' i z := fun i => by
    obtain ⟨A⟩ := exists_pk h hL i hRim
    obtain ⟨A'⟩ := exists_pk h' hL' i hRim
    exact hvan n R P P' N δ e e' m m' i ((le_max_right _ _).trans (le_max_left _ _)) (tw i) A A'
  have hVo : IsOpen (Qd P e ∩ Qd P' e') := (Qd_open h e).inter (Qd_open h' e')
  have hVg : ∀ {a : ℝ}, a ≤ 4 → rw' P '' box (cells n a) 0 Hh ⊆ Qd P e ∩ Qd P' e' := fun ha =>
    subset_inter (row_Qd h hL ha) (by rw [row_image hpl ha]; exact row_Qd h' hL' ha)
  have hsw : ∀ (i : Fin n) (z : ℂ), |Real.log ‖z‖ - Real.log ‖gf P i rCenter‖| ≤ R₁ →
      (z ∈ Qd P e ↔ z ∈ Qd P' e') := fun i z hl => by
    have h1 := (tw i).ub
    have h2 := (tw i).ctr
    exact ⟨fun hz => (h1.subset ⟨hz, hl.trans_lt hR1⟩).1, fun hz => (h1.superset ⟨hz, by rw [← h2]; exact hl.trans_lt hR1⟩).1⟩
  have t1 : TrB P (Qd P e) (Qd P e ∩ Qd P' e') ε := by
    refine hloc (rw' P) (Qd P e) _ (row_gated h (Qd_dm e) fun i z hz => gate_Qd h hL.off i hz) (Qd_open h e)
      (Qd_H h e) hVo inter_subset_left (hVg (by norm_num)) (rw'_size h) fun i z hz hl => ?_
    rw [rw'_cpt P i] at hl
    exact ⟨hz, (hsw i z hl).1 hz⟩
  have t2 : TrB P (Qd P' e') (Qd P e ∩ Qd P' e') ε := by
    intro r Φ hΦ ho
    rw [row_image hpl (by norm_num)] at hΦ
    refine hloc (rw' P') (Qd P' e') _ (row_gated h' (Qd_dm e') fun i z hz => gate_Qd h' hL'.off i hz) (Qd_open h' e')
      (Qd_H h' e') hVo inter_subset_right (by rw [← row_image hpl (by norm_num)]; exact hVg (by norm_num))
      (rw'_size h') (fun i z hz hl => ?_) r Φ hΦ ho
    rw [rw'_cpt P' i, ← gf_congr hpl i center_box] at hl
    exact ⟨(hsw i z hl).2 hz, hz⟩
  refine le_trans (af_final ?_) (haf P P' N B δ k e e' K K' m m' η ε h h' hpl hL hL' hη0 hv t1 t2)
  have h1 : c * η ^ 2 ≤ ε := by
    have h2 : η ≤ 1 := min_le_left _ _
    have h3 : η ≤ ε / (c + 1) := min_le_right _ _
    have h4 : η ^ 2 ≤ η := by nlinarith
    calc c * η ^ 2 ≤ (c + 1) * (ε / (c + 1)) := by
          refine mul_le_mul (by linarith) (h4.trans h3) (by positivity) (by positivity)
      _ = ε := by field_simp
  linarith

end IGBlueprint.Lib.Wid.N11_4Rno
