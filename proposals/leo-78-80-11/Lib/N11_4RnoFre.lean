import IGBlueprint.Lib.N11_4RnoMch

/-! # Node 11.4, `NearOrd`: the match at the boundary points of the window off the two domains -/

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

/-! ### A boundary point seen in one chart -/

namespace Pk

variable (A : Pk k cL cR P e i m) {p : ℂ} {𝒰 : Ultrafilter ℂ} {x : ℝ}

/-- In the chart of the word the points tend to the boundary point `G x`. -/
theorem at_lim (h : P.valid N B δ) (hm : ∀ᶠ z in (𝒰 : Filter ℂ), z ∈ A.Q) (hx : Tendsto A.M 𝒰 (𝓝 (x : ℂ))) :
    Tendsto (fun z => pt (nc P.d z)) 𝒰 (𝓝 (A.G x)) := by
  have h1 : Tendsto A.M 𝒰 (𝓝[H] (x : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨hx, by
    filter_upwards [hm] with z hz using (A.Q_cht h).up z hz⟩
  refine ((A.rm.land x).comp h1).congr' ?_
  filter_upwards [hm] with z hz
  show pt (invFunOn A.Y A.S (A.Y (nc P.d z))) = _
  rw [inv_Y A.rm (A.nc_S h hz)]

theorem at_path (h : P.valid N B δ) (h𝒰 : (𝒰 : Filter ℂ) ≤ 𝓝 p) (hm : ∀ᶠ z in (𝒰 : Filter ℂ), z ∈ A.Q) (hx : Tendsto A.M 𝒰 (𝓝 (x : ℂ)))
    (hp : p ∈ dm P.d) : A.G x = pt (nc P.d p) := by
  have h1 : ContinuousAt (nc P.d) p := ((nc_cht h.1).diff.differentiableAt ((dm_open h.1).mem_nhds hp)).continuousAt
  exact tendsto_nhds_unique (A.at_lim h hm hx) (pt_open.continuous.continuousAt.tendsto.comp (h1.tendsto.comp h𝒰))

/-- A boundary point off the half-plane comes from a real point. -/
theorem at_real (h : P.valid N B δ) (h𝒰 : (𝒰 : Filter ℂ) ≤ 𝓝 p) (hm : ∀ᶠ z in (𝒰 : Filter ℂ), z ∈ A.Q) (hx : Tendsto A.M 𝒰 (𝓝 (x : ℂ)))
    (hp : p ∉ dm P.d) (hB : x ∉ A.Bad) : ∃ v : ℝ, A.G x = realPt v ∧ Tendsto (nc P.d) 𝒰 (𝓝 (v : ℂ)) ∧ P.d.f (realPt v) = pt p := by
  have h0 := A.at_lim h hm hx
  have hval : ∀ {g : ℂ}, A.G x = pt g → Tendsto (nc P.d) 𝒰 (𝓝 g) := fun {g} e => by
    rw [e] at h0
    exact (N4_5.continuousAt_value (OnePoint.coe_ne_infty g)).tendsto.comp h0
  obtain ⟨v, b1⟩ : ∃ v : ℝ, A.G x = realPt v := by
    by_cases hs : x ∈ A.L ∪ A.R
    · obtain ⟨-, -, h3, -⟩ := A.rm.strand x hB hs
      have h8 : 0 ≤ (A.a.η (A.θ x)).im := ge_of_tendsto ((Complex.continuous_im.tendsto _).comp (hval h3))
        (hm.mono fun z hz => le_of_lt (show 0 < (nc P.d z).im from nc_mem (A.Q_dm hz)))
      rcases eq_or_lt_of_le h8 with h4 | h4
      · refine ⟨(A.a.η (A.θ x)).re, h3.trans (congrArg pt ?_)⟩
        exact Complex.ext rfl (by simpa using h4.symm)
      · exfalso
        have h5 : ContinuousAt (fc P.d) (A.a.η (A.θ x)) :=
          ((fc_diff h.1).differentiableAt (QuantumZipper.isOpen_H.mem_nhds h4)).continuousAt
        have h6 : Tendsto (fun z : ℂ => z) 𝒰 (𝓝 (fc P.d (A.a.η (A.θ x)))) := by
          refine (h5.tendsto.comp (hval h3)).congr' ?_
          filter_upwards [hm] with z hz using fc_nc (A.Q_dm hz)
        rw [tendsto_nhds_unique (show Tendsto (fun z : ℂ => z) 𝒰 (𝓝 p) from h𝒰) h6] at hp
        exact hp (mem_image_of_mem _ h4)
    · obtain ⟨v, b1, -⟩ := A.rm.free x hB (fun hh => hs (Or.inl hh)) fun hh => hs (Or.inr hh)
      exact ⟨v, b1⟩
  refine ⟨v, b1, hval b1, ?_⟩
  have h7 : Tendsto (fun z => pt (nc P.d z)) 𝒰 (𝓝[closure half] (realPt v)) := tendsto_nhdsWithin_iff.2 ⟨b1 ▸ h0, by
    filter_upwards [hm] with z hz using subset_closure (mem_image_of_mem _ (nc_mem (A.Q_dm hz)))⟩
  refine tendsto_nhds_unique ((f_cont h (realPt v) (real_cl v).1).tendsto.comp h7)
    (Tendsto.congr' ?_ (pt_open.continuous.continuousAt.tendsto.comp h𝒰))
  filter_upwards [hm] with z hz
  show pt z = P.d.f (pt (nc P.d z))
  rw [(fc_pt h.1 (nc_mem (A.Q_dm hz))).1, fc_nc (A.Q_dm hz)]

theorem at_free (h : P.valid N B δ) (h𝒰 : (𝒰 : Filter ℂ) ≤ 𝓝 p) (hm : ∀ᶠ z in (𝒰 : Filter ℂ), z ∈ A.Q) (hx : Tendsto A.M 𝒰 (𝓝 (x : ℂ)))
    (hp : p ∉ dm P.d) (hB : x ∉ A.Bad) (hs : x ∉ A.L ∪ A.R) : ∃ v : ℝ, A.G x = realPt v ∧ v ∉ P.d.w.marks ∧
      A.ht x = P.d.w.heights k v ∧ Tendsto (nc P.d) 𝒰 (𝓝 (v : ℂ)) ∧ P.d.f (realPt v) = pt p := by
  obtain ⟨u, c1, c2, c3⟩ := A.at_real h h𝒰 hm hx hp hB
  obtain ⟨v, b1, b2, -, b4⟩ := A.rm.free x hB (fun hh => hs (Or.inl hh)) fun hh => hs (Or.inr hh)
  obtain rfl : u = v := realPt_inj (c1.symm.trans b1)
  exact ⟨u, b1, b2, b4, c2, c3⟩

/-- The order of two free points. -/
theorem free_iff {x y u v : ℝ} (h1 : x ∉ A.Bad) (h2 : y ∉ A.Bad) (h3 : x ∉ A.L ∪ A.R) (h4 : y ∉ A.L ∪ A.R) (h5 : A.G x = realPt u)
    (h6 : A.G y = realPt v) (hne : x ≠ y) : (x < y ↔ u < v) ∧ u ≠ v := by
  rcases lt_or_gt_of_ne hne with h | h
  · have := A.rm.mono x h1 y h2 h3 h4 u v h5 h6 h
    exact ⟨⟨fun _ => this, fun _ => h⟩, this.ne⟩
  · have := A.rm.mono y h2 x h1 h4 h3 v u h6 h5 h
    exact ⟨⟨fun h' => absurd h' h.not_gt, fun h' => absurd h' this.not_gt⟩, this.ne'⟩

end Pk

omit [Tall] in
theorem q_rail : q.re ∈ N11_1FinRail.J ∧ q.im = 0 := ⟨by simpa [q] using q_mem, by simp [q]⟩

namespace Tw

variable (t : Tw P P' e e' i N B δ R)

include t

/-- The two domains agree in the window. -/
theorem dm_iff {p : ℂ} (hZ : pt p ∈ Zi P i R) : p ∈ dm P.d ↔ p ∈ dm P'.d := by
  have key : ∀ {d d' : ChordData}, d.good → d'.good → d.region ∩ Zi P i R = d'.region ∩ Zi P i R → p ∈ dm d →
      p ∈ dm d' := fun {d d'} hd hd' e hz => by
    have h2 : pt p ∈ d'.region := (e.subset ⟨pt_dm hd ▸ mem_image_of_mem _ hz, hZ⟩).1
    rw [← pt_dm hd'] at h2
    obtain ⟨w, hw, e⟩ := h2
    rwa [← pt_inj e]
  exact ⟨key t.v.1 t.v'.1 t.ag.1, key t.v'.1 t.v.1 t.ag.1.symm⟩

/-- A boundary point of the window. -/
theorem front (A : Pk k cL cR P e i m) {p : ℂ} (hp : p ∈ frontier (Ob P e i R)) (hl : |Real.log ‖p‖ - Real.log ‖gf P i rCenter‖| < R) :
    p ≠ 0 ∧ p ∉ Qd P e ∧ p ∉ Qd P' e' ∧ pt p ∈ Zi P i R ∧ (p ∈ dm P.d ↔ p ∈ dm P'.d) := by
  have hp0 : p ≠ 0 := fun e0 => by
    subst e0
    set l := Real.log ‖gf P i rCenter‖ with hl
    obtain ⟨z, hz, hzO⟩ := Metric.mem_closure_iff.1 (frontier_subset_closure hp) (Real.exp (l - R)) (Real.exp_pos _)
    have h1 := (abs_lt.1 (ob_ub hz).2).1
    have h2 : 0 < ‖z‖ := norm_pos_iff.2 (ne_of_H (dm_H t.v.1 (A.Q_dm (t.ob_Q A hz))))
    rw [dist_eq_norm, zero_sub, norm_neg] at hzO
    have h3 := (Real.log_lt_log h2 hzO)
    rw [Real.log_exp] at h3
    linarith
  have hnV : p ∉ Ub P e i R := fun hpV => by
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 (frontier_subset_closure hp) _ t.ub_open.connectedComponentIn (mem_connectedComponentIn hpV)
    have h2 : p ∈ Ob P e i R := by
      unfold Ob
      rw [connectedComponentIn_eq hz2, ← connectedComponentIn_eq hz1]
      exact mem_connectedComponentIn hpV
    rw [t.ob_open.frontier_eq] at hp
    exact hp.2 h2
  have hZ : pt p ∈ Zi P i R := (mem_Zi t.v hp0).2 hl.le
  exact ⟨hp0, fun h => hnV ⟨h, hl⟩, fun h => hnV (t.ub ▸ ⟨h, t.ctr ▸ hl⟩), hZ, t.dm_iff hZ⟩

/-- **The order of a free access and of the point `q` of the lower rail.** -/
theorem free_q (A : Pk k cL cR P e i m) {v v' : ℝ} (h1 : P.d.f (realPt v) ∈ Zi P i R) (h0 : P.d.f (realPt v) = P'.d.f (realPt v'))
    (h2 : (v : ℂ) ∈ closure (nc P.d '' Ob P e i R))
    (h3 : Tendsto (localCoord (InverseOn P'.d.f half ∘ P.d.f)) (𝓝[H] (v : ℂ)) (𝓝 (v' : ℂ)))
    (h3' : Tendsto (localCoord (InverseOn P.d.f half ∘ P'.d.f)) (𝓝[H] (v' : ℂ)) (𝓝 (v : ℂ))) :
    v < (gp P i q).re ↔ v' < (gp P' i q).re := by
  have hnb : ∀ s : ℝ, (𝓝[H] (s : ℂ)).NeBot := fun s => N4_5X.nhdsWithin_QH_neBot s
  have hrail : ∀ {Q : Partition n}, Q.valid N B δ → ∀ p : ℂ, p.re ∈ N11_1FinRail.J → p.im = 0 → ((gp Q i p).re < (gp Q i q).re ↔ p.re < 7 / 2) :=
    fun {Q} hQ p hp hp0 => by
      have e1 : p = ((p.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using hp0)
      have e2 : q = (((7 / 2 : ℝ)) : ℂ) := by simp [q]
      have hq : (7 / 2 : ℝ) ∈ N11_1FinRail.J := by have := q_rail.1; rw [e2] at this; simpa using this
      rw [e2]
      constructor
      · intro hh
        by_contra hn
        rcases eq_or_lt_of_le (not_lt.1 hn) with h | h
        · rw [h, ← e1] at hh; exact lt_irrefl _ hh
        · have := (gp_rail hQ i).mono hq hp h
          rw [← e1] at this
          exact absurd hh this.not_gt
      · intro hh
        have := (gp_rail hQ i).mono hp hq hh
        rwa [← e1] at this
  have hp0 : ∀ {Q : Partition n}, Q.valid N B δ → ∀ p : ℂ, p.re ∈ N11_1FinRail.J → p.im = 0 → Q.place i p = Q.d.f (realPt (gp Q i p).re) :=
    fun {Q} hQ p h1 h2 => by
      obtain ⟨s, -, a2, -⟩ := rail_pt hQ i h1 (Or.inl h2)
      rw [← a2]; rfl
  have hin : ∀ p : ℂ, p.re ∈ N11_1FinRail.J → p.im = 0 → p ∈ withRails := fun p h1 h2 => withRails_eq ▸ rail_tall h1 (Or.inl h2)
  have caseA : ∀ p : ℂ, p.re ∈ N11_1FinRail.J → p.im = 0 → v = (gp P i p).re → (v < (gp P i q).re ↔ v' < (gp P' i q).re) := fun p a1 a2 a3 => by
    obtain ⟨-, -, b3⟩ := t.rail_match (k := k) a1 (Or.inl a2) (by rw [hp0 t.v p a1 a2, ← a3]; exact h1)
    have := hnb v
    rw [← a3] at b3
    have e1 : v' = (gp P' i p).re := by exact_mod_cast tendsto_nhds_unique h3 b3
    rw [a3, e1, hrail t.v p a1 a2, hrail t.v' p a1 a2]
  by_cases hA : ∃ p : ℂ, p.re ∈ N11_1FinRail.J ∧ p.im = 0 ∧ v = (gp P i p).re
  · obtain ⟨p, a1, a2, a3⟩ := hA
    exact caseA p a1 a2 a3
  by_cases hA' : ∃ p : ℂ, p.re ∈ N11_1FinRail.J ∧ p.im = 0 ∧ v' = (gp P' i p).re
  · obtain ⟨p, a1, a2, a3⟩ := hA'
    refine caseA p a1 a2 ?_
    have hpt := rail_tall a1 (Or.inl a2)
    have := rail_nb hpt
    have hlim : ∀ {Q : Partition n}, Q.valid N B δ → Tendsto (gp Q i) (𝓝[box N11_1FinRail.J 0 Hh] p) (𝓝 (((gp Q i p).re : ℝ) : ℂ)) := fun {Q} hQ => by
      have e2 : gp Q i p = (((gp Q i p).re : ℝ) : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact (gp_rail hQ i).real p a1 (Or.inl a2))
      rw [← e2]; exact ((gp_rail hQ i).cont p hpt).mono box_tall
    obtain ⟨-, -, b2⟩ := free_match t.v' t.v t.ag' (F := 𝓝[box N11_1FinRail.J 0 Hh] p) (φ := gp P' i) (φ' := gp P i)
      (by filter_upwards [self_mem_nhdsWithin] with z hz using gp_up t.v' i hz)
      (by filter_upwards [self_mem_nhdsWithin] with z hz using gp_up t.v i hz)
      (by filter_upwards [self_mem_nhdsWithin] with z hz
          rw [← gf_eq t.v i (box_tall hz), ← gf_eq t.v' i (box_tall hz), gf_congr t.pl i hz])
      (hlim t.v') (hlim t.v) (by rw [← a3, ← h0]; exact h1)
    have := hnb v'
    rw [← a3] at b2
    exact_mod_cast tendsto_nhds_unique h3' b2
  push Not at hA hA'
  obtain ⟨p, a1, a2, ⟨R₁, a3, a4⟩, V, b1, b2, b3, b4, b5⟩ := t.seat 0 (Or.inl rfl)
  have hZ := t.seat_Zi a3 a4
  obtain ⟨-, -, c3⟩ := t.rail_match (k := k) a1 (Or.inl a2) hZ
  rw [low_rail t.v i hA q_rail.1 q_rail.2 a1 a2, low_rail t.v' i hA' q_rail.1 q_rail.2 a1 a2]
  refine t.ord_iff A h1 h2 h3 (by rw [← hp0 t.v p a1 a2]; exact hZ) ?_ c3 (hA p a1 a2)
  have e2 : gp P i p = (((gp P i p).re : ℝ) : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact (gp_rail t.v i).real p a1 (Or.inl a2))
  rw [← e2]
  refine closure_mono ?_ (((gp_rail t.v i).cont p (rail_tall a1 (Or.inl a2))).mono (b1.trans box_tall)|>.mem_closure_image b4)
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨gf P i z, ?_, nc_gf t.v i (b1 hz)⟩
  refine (b2.image _ ((gf_diff t.v i).continuousOn.mono b1)).subset_connectedComponentIn ⟨_, b3, rfl⟩ ?_ (mem_image_of_mem _ hz)
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨A.Q_Qd ((A.gt t.v).maps (b1 hw)), b5 w hw⟩

/-- **The match at a boundary point off the two domains.** -/
theorem free_case (A : Pk k cL cR P e i m) (A' : Pk k cL cR P' e' i m') {p : ℂ} (hZ : pt p ∈ Zi P i R) (hp : p ∉ dm P.d) (hp' : p ∉ dm P'.d)
    {𝒰 : Ultrafilter ℂ} (h𝒰 : (𝒰 : Filter ℂ) ≤ 𝓝[Ob P e i R] p) {x y : ℝ} (hx : Tendsto A.M 𝒰 (𝓝 (x : ℂ))) (hy : Tendsto A'.M 𝒰 (𝓝 (y : ℂ)))
    (h1 : x ∉ A.Bad) (h2 : y ∉ A'.Bad) (a1 : x ∉ A.L ∪ A.R) (a1' : y ∉ A'.L ∪ A'.R) (h3 : x ≠ (A.Pt q).re) (h4 : y ≠ (A'.Pt q).re) :
    A.ht x = A'.ht y ∧ (x < (A.Pt q).re ↔ y < (A'.Pt q).re) := by
  have hO : ∀ᶠ z in (𝒰 : Filter ℂ), z ∈ Ob P e i R := h𝒰 self_mem_nhdsWithin
  have hm : ∀ᶠ z in (𝒰 : Filter ℂ), z ∈ A.Q := hO.mono fun z hz => t.ob_Q A hz
  have hm' : ∀ᶠ z in (𝒰 : Filter ℂ), z ∈ A'.Q := hO.mono fun z hz => t.ob_Q' A' hz
  obtain ⟨v, a2, a3, a4, a5, a6⟩ := A.at_free t.v (h𝒰.trans nhdsWithin_le_nhds) hm hx hp h1 a1
  obtain ⟨v', a2', a3', a4', a5', a6'⟩ := A'.at_free t.v' (h𝒰.trans nhdsWithin_le_nhds) hm' hy hp' h2 a1'
  have e1 : ∀ᶠ z in (𝒰 : Filter ℂ), nc P.d z ∈ H := hm.mono fun z hz => nc_mem (A.Q_dm hz)
  have e2 : ∀ᶠ z in (𝒰 : Filter ℂ), nc P'.d z ∈ H := hm'.mono fun z hz => nc_mem (A'.Q_dm hz)
  have e3 : ∀ᶠ z in (𝒰 : Filter ℂ), fc P.d (nc P.d z) = fc P'.d (nc P'.d z) := by
    filter_upwards [hm, hm'] with z hz hz'
    rw [fc_nc (A.Q_dm hz), fc_nc (A'.Q_dm hz')]
  obtain ⟨b1, b2, b3⟩ := free_match t.v t.v' t.ag e1 e2 e3 a5 a5' (by rw [a6]; exact hZ)
  obtain ⟨-, -, b3'⟩ := free_match t.v' t.v t.ag' e2 e1 (e3.mono fun _ h => h.symm) a5' a5 (by rw [a6']; exact hZ)
  obtain ⟨-, c2⟩ := heights_of (k := k) t.v t.v' a3 a3' b1
  refine ⟨by rw [a4, a4', c2], ?_⟩
  obtain ⟨d1, d2, d3, -⟩ := A.rail_free t.v q_rail.1 (Or.inl q_rail.2)
  obtain ⟨d1', d2', d3', -⟩ := A'.rail_free t.v' q_rail.1 (Or.inl q_rail.2)
  rw [(A.free_iff h1 d2 a1 d3 a2 d1 h3).1, (A'.free_iff h2 d2' a1' d3' a2' d1' h4).1]
  refine t.free_q A (by rw [a6]; exact hZ) b2 ?_ b3 b3'
  exact mem_closure_of_tendsto a5 (hO.mono fun z hz => mem_image_of_mem _ hz)

end Tw

end IGBlueprint.Lib.Wid.N11_4Rno
