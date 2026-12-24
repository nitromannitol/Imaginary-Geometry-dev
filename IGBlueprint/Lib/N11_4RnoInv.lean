import IGBlueprint.Lib.N11_4RnoFre

/-! # Node 11.4, `NearOrd`: the inverse of the chart of one component, and the points where a path meets the line -/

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

namespace Pk

variable (A : Pk k cL cR P e i m)

/-- The inverse of the chart, in the physical coordinate. -/
def Zf (ζ : ℂ) : ℂ := fc P.d (invFunOn A.Y A.S ζ)

theorem inv_mem {ζ : ℂ} (hζ : ζ ∈ H) : invFunOn A.Y A.S ζ ∈ A.S ∧ A.Y (invFunOn A.Y A.S ζ) = ζ :=
  ⟨invFunOn_mem (A.rm.side.bij.surjOn hζ), invFunOn_eq (A.rm.side.bij.surjOn hζ)⟩

theorem Zf_Q {ζ : ℂ} (hζ : ζ ∈ H) : A.Zf ζ ∈ A.Q := mem_image_of_mem _ (A.inv_mem hζ).1

theorem nc_Zf (h : P.valid N B δ) {ζ : ℂ} (hζ : ζ ∈ H) : nc P.d (A.Zf ζ) = invFunOn A.Y A.S ζ := nc_fc h.1 (A.S_H (A.inv_mem hζ).1)

theorem Zf_cont (h : P.valid N B δ) : ContinuousOn A.Zf H := by
  have h2 := inv_diff A.S_open A.rm.side.diff A.rm.side.bij.injOn
  rw [show A.Y '' A.S = H from A.rm.side.bij.image_eq] at h2
  exact (fc_diff h.1).continuousOn.comp h2.continuousOn fun ζ hζ => A.S_H (A.inv_mem hζ).1

theorem M_Zf (h : P.valid N B δ) {ζ : ℂ} (hζ : ζ ∈ H) : A.M (A.Zf ζ) = ζ := by
  show A.Y (nc P.d (A.Zf ζ)) = ζ
  rw [A.nc_Zf h hζ, (A.inv_mem hζ).2]

theorem Zf_M (h : P.valid N B δ) {z : ℂ} (hz : z ∈ A.Q) : A.Zf (A.M z) = z :=
  (A.Q_cht h).inj (A.Zf_Q ((A.Q_cht h).up z hz)) hz (A.M_Zf h ((A.Q_cht h).up z hz))

theorem inv_lim {x : ℝ} {g : ℂ} (e1 : A.G x = pt g) : Tendsto (invFunOn A.Y A.S) (𝓝[H] (x : ℂ)) (𝓝 g) := by
  have h4 := A.rm.land x
  rw [e1] at h4
  exact (N4_5.continuousAt_value (OnePoint.coe_ne_infty g)).tendsto.comp h4

/-- The inverse has a limit at the boundary points whose physical point is finite. -/
theorem Zf_lim (h : P.valid N B δ) {x : ℝ} {g p : ℂ} (hg : pt g ∈ closure half) (e1 : A.G x = pt g) (hp : P.d.f (pt g) = pt p) :
    Tendsto A.Zf (𝓝[H] (x : ℂ)) (𝓝 p) := by
  have h1 : Tendsto (fun ζ => pt (invFunOn A.Y A.S ζ)) (𝓝[H] (x : ℂ)) (𝓝[closure half] (pt g)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨e1 ▸ A.rm.land x, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ζ hζ using subset_closure (mem_image_of_mem _ (A.S_H (A.inv_mem hζ).1))
  have h2 := (f_cont h (pt g) hg).tendsto.comp h1
  rw [hp] at h2
  refine ((N4_5.continuousAt_value (OnePoint.coe_ne_infty p)).tendsto.comp h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ζ hζ
  show value (P.d.f (pt (invFunOn A.Y A.S ζ))) = _
  rw [(fc_pt h.1 (A.S_H (A.inv_mem hζ).1)).1, value_pt]; rfl

/-- Points of the path in the open half-plane come near every point of a side. -/
theorem near_path {y : ℝ} (hs : y ∈ A.L ∪ A.R) {r : ℝ} (hr : 0 < r) :
    ∃ u, |u - y| < r ∧ u ∉ A.Bad ∧ 0 < (A.a.η (A.θ u)).im ∧ ((y ∈ A.L ∧ u ∈ A.L) ∨ (y ∈ A.R ∧ u ∈ A.R)) := by
  have key : ∀ {D : Set ℝ}, IsOpen D → y ∈ D → (∀ x z : ℝ, x < z → Ioo x z ⊆ D → ∃ u ∈ Ioo x z, u ∉ A.Bad ∧ 0 < (A.a.η (A.θ u)).im) →
      ∃ u ∈ D, |u - y| < r ∧ u ∉ A.Bad ∧ 0 < (A.a.η (A.θ u)).im := fun {D} hD hy hd => by
    obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hD y hy
    have hm : 0 < min r ρ := lt_min hr hρ
    have hsub : Ioo y (y + min r ρ) ⊆ D := fun u hu => hb (by
      rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith [hu.1])]
      linarith [hu.2, min_le_right r ρ])
    obtain ⟨u, hu, h1, h2⟩ := hd y (y + min r ρ) (by linarith) hsub
    exact ⟨u, hsub hu, by rw [abs_of_pos (by linarith [hu.1])]; linarith [hu.2, min_le_left r ρ], h1, h2⟩
  rcases hs with hs | hs
  · obtain ⟨u, h1, h2, h3, h4⟩ := key A.rm.opL hs fun x z h1 h2 => A.rm.dens x z h1 (Or.inl h2)
    exact ⟨u, h2, h3, h4, Or.inl ⟨hs, h1⟩⟩
  · obtain ⟨u, h1, h2, h3, h4⟩ := key A.rm.opR hs fun x z h1 h2 => A.rm.dens x z h1 (Or.inr h2)
    exact ⟨u, h2, h3, h4, Or.inr ⟨hs, h1⟩⟩

/-- A real point of a side is on the path, and it is a limit of points of the path in the open half-plane. -/
theorem real_near {y v : ℝ} (hs : y ∈ A.L ∪ A.R) (hG : A.G y = realPt v) :
    (v : ℂ) ∈ closure (H ∩ pt ⁻¹' (e.map P.core).trace) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhdsWithin_iff.1 ((A.inv_lim (show A.G y = pt (v : ℂ) from hG)).eventually
    (closedBall_mem_nhds _ (half_pos hε)))
  obtain ⟨u, h1, h2, h3, h4⟩ := A.near_path hs hr
  obtain ⟨-, h5, h6, -⟩ := A.rm.strand u h2 (h4.elim (fun h => Or.inl h.2) fun h => Or.inr h.2)
  refine ⟨A.a.η (A.θ u), ⟨h3, ?_⟩, ?_⟩
  · show pt _ ∈ (e.map P.core).trace
    rw [A.cut]
    exact (N11_1Rep.pt_mem_cut A.fine A.le _).2 ⟨_, h5.le, rfl⟩
  have : (𝓝[H] (u : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot u
  have h7 : A.a.η (A.θ u) ∈ closedBall (v : ℂ) (ε / 2) := by
    refine isClosed_closedBall.mem_of_tendsto (A.inv_lim h6) ?_
    have hu : (u : ℂ) ∈ ball (y : ℂ) r := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]; exact h1
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hu), self_mem_nhdsWithin] with ζ h8 h9 using hb ⟨h8, h9⟩
  rw [dist_comm]
  exact (mem_closedBall.1 h7).trans_lt (by linarith)

end Pk

/-- **A point where one path meets the line belongs to the other path too.** -/
theorem contact_tr (h : P.valid N B δ) (h' : P'.valid N B δ) (hr : P.d.region ∩ Zi P i R = P'.d.region ∩ Zi P i R)
    (he : e.trace ⊆ closure half) (he' : e'.trace ⊆ closure half) (hm : ∀ x ∈ (P.physical e).trace, x ∈ Zi P i R → x ∈ (P'.physical e').trace)
    (A : Pk k cL cR P e i m) {y v v' : ℝ} (hs : y ∈ A.L ∪ A.R) (hG : A.G y = realPt v) {p : ℂ} (hp0 : p ≠ 0)
    (hl : |Real.log ‖p‖ - Real.log ‖gf P i rCenter‖| < R) (hp : P.d.f (realPt v) = pt p)
    (ht : Tendsto (localCoord (InverseOn P'.d.f half ∘ P.d.f)) (𝓝[H] (v : ℂ)) (𝓝 (v' : ℂ))) : realPt v' ∈ (e'.map P'.core).trace := by
  have hne : (𝓝[H ∩ pt ⁻¹' (e.map P.core).trace] (v : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (A.real_near hs hG)
  have h1 : Tendsto (fun g => pt (tr P P' g)) (𝓝[H ∩ pt ⁻¹' (e.map P.core).trace] (v : ℂ)) (𝓝 (pt (v' : ℂ))) :=
    pt_open.continuous.continuousAt.tendsto.comp (ht.mono_left (nhdsWithin_mono _ inter_subset_left))
  refine (N19_2.isCompact_trace _).isClosed.mem_of_tendsto h1 ?_
  have h2 : Tendsto (fun g : ℂ => P.d.f (pt g)) (𝓝[H] (v : ℂ)) (𝓝 (pt p)) := by
    rw [← hp]
    refine (f_cont h (realPt v) (real_cl v).1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (pt_open.continuous.continuousAt.tendsto (x := (v : ℂ))).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with g hg using subset_closure (mem_image_of_mem _ hg)
  have h3 := h2.eventually (isOpen_interior.mem_nhds (mem_Zi_int h hp0 hl))
  filter_upwards [nhdsWithin_mono _ inter_subset_left h3, self_mem_nhdsWithin] with g h4 h5
  exact wd_maps h h' hr he he' hm ⟨h5.1, h4⟩ h5.2

namespace Tw

variable (t : Tw P P' e e' i N B δ R)

include t

theorem zi : Zi P i R = Zi P' i R := by unfold Zi; rw [level_center t.v, level_center t.v', t.ctr]

/-- A half ball of the chart goes into the window. -/
theorem half_ball (A : Pk k cL cR P e i m) {p : ℂ} {R₁ : ℝ} (hR₁ : R₁ ≤ R) (hl : |Real.log ‖p‖ - Real.log ‖gf P i rCenter‖| < R₁) (hp0 : p ≠ 0)
    {𝒰 : Ultrafilter ℂ} (h𝒰 : (𝒰 : Filter ℂ) ≤ 𝓝[Ob P e i R] p) {x : ℝ} (hx : Tendsto A.M 𝒰 (𝓝 (x : ℂ)))
    (hZ : Tendsto A.Zf (𝓝[H] (x : ℂ)) (𝓝 p)) :
    ∃ r > 0, ∀ ζ ∈ ball (x : ℂ) r ∩ H, A.Zf ζ ∈ Ob P e i R ∧ |Real.log ‖A.Zf ζ‖ - Real.log ‖gf P i rCenter‖| < R₁ := by
  have hO : ∀ᶠ z in (𝒰 : Filter ℂ), z ∈ Ob P e i R := h𝒰 self_mem_nhdsWithin
  have hm : ∀ᶠ z in (𝒰 : Filter ℂ), z ∈ A.Q := hO.mono fun z hz => t.ob_Q A hz
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhdsWithin_iff.1 (hZ.eventually ((lvl_cont hp0).eventually (gt_mem_nhds hl)))
  refine ⟨r, hr, ?_⟩
  have hc : IsPreconnected (A.Zf '' (ball (x : ℂ) r ∩ H)) :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _ ((A.Zf_cont t.v).mono inter_subset_right)
  obtain ⟨z, hz1, hz2, hz3⟩ := (hO.and (hm.and (hx.eventually (ball_mem_nhds _ hr)))).exists
  have hsub : A.Zf '' (ball (x : ℂ) r ∩ H) ⊆ Ob P e i R := by
    have h4 : z ∈ A.Zf '' (ball (x : ℂ) r ∩ H) := ⟨A.M z, ⟨hz3, (A.Q_cht t.v).up z hz2⟩, A.Zf_M t.v hz2⟩
    unfold Ob at hz1 ⊢
    rw [connectedComponentIn_eq hz1]
    refine hc.subset_connectedComponentIn h4 ?_
    rintro _ ⟨ζ, hζ, rfl⟩
    exact ⟨A.Q_Qd (A.Zf_Q hζ.2), (show _ < R₁ from hb hζ).trans_le hR₁⟩
  exact fun ζ hζ => ⟨hsub (mem_image_of_mem _ hζ), hb hζ⟩

/-- A rail point lies on one side of both paths. -/
theorem sides (A : Pk k cL cR P e i m) (A' : Pk k cL cR P' e' i m') {r : ℂ} (r1 : r.re ∈ N11_1FinRail.J) (r2 : r.im = 0 ∨ r.im = Hh) :
    ((∀ x ∈ A.L ∪ A.R, x < (A.Pt r).re) ∧ ∀ y ∈ A'.L ∪ A'.R, y < (A'.Pt r).re) ∨
      ((∀ x ∈ A.L ∪ A.R, (A.Pt r).re < x) ∧ ∀ y ∈ A'.L ∪ A'.R, (A'.Pt r).re < y) := by
  obtain ⟨d1, d2, d3, -⟩ := A.rail_free t.v r1 r2
  obtain ⟨d1', d2', d3', -⟩ := A'.rail_free t.v' r1 r2
  rcases (t.rail_all (k := k) r1 r2).1 with ⟨u1, u2⟩ | ⟨u1, u2⟩
  · exact Or.inl ⟨fun x hx => A.rm.pos _ d2 x hx d3 _ d1 u1, fun y hy => A'.rm.pos _ d2' y hy d3' _ d1' u2⟩
  · exact Or.inr ⟨fun x hx => A.rm.neg _ d2 x hx d3 _ d1 u1, fun y hy => A'.rm.neg _ d2' y hy d3' _ d1' u2⟩

theorem ord_side (A : Pk k cL cR P e i m) (A' : Pk k cL cR P' e' i m') {x y : ℝ} (hs : x ∈ A.L ∪ A.R) (hs' : y ∈ A'.L ∪ A'.R) :
    x < (A.Pt q).re ↔ y < (A'.Pt q).re := by
  rcases t.sides A A' q_rail.1 (Or.inl q_rail.2) with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨fun _ => b y hs', fun _ => a x hs⟩
  · exact ⟨fun h => absurd h (a x hs).not_gt, fun h => absurd h (b y hs').not_gt⟩

end Tw

end IGBlueprint.Lib.Wid.N11_4Rno
