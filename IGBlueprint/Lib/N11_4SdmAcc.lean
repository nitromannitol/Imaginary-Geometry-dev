import IGBlueprint.Lib.N11_4SdmRdr
import IGBlueprint.Lib.N11_4RnrCls

/-! # Node 11.4, seen twins: common boundary points of the components of two chords

`Ac`: `x` and `y` are the same boundary point of a common piece `O`. `none_of`: if the rests of the strokes do not touch `O`, they are not on its boundary.
`no_cross`: if they match on `O`, a point which is seen from the first chord is seen from the second one. `no_swap`: the sides of the strokes agree. -/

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

variable {k B B' cL cR l R : ℝ} {F F' : ℂ → ℂ} {E E' : ℂ → ℝ} {g g' : ChordData} {τ τ' : Curve} {O : Set ℂ} {c : Sph}

/-! ### Two small facts -/

theorem pt_int {l R : ℝ} {z : ℂ} (h0 : z ≠ 0) (hl : |Real.log ‖z‖ - l| < R) : pt z ∈ interior (band l R) := by
  have h1 : {w : ℂ | w ≠ 0 ∧ |Real.log ‖w‖ - l| < R} ∈ 𝓝 z := inter_mem (isOpen_ne.mem_nhds h0) ((lvl_cont (l := l) h0).eventually (gt_mem_nhds hl))
  obtain ⟨V, hV, hVo, hzV⟩ := _root_.mem_nhds_iff.1 h1
  refine mem_interior.2 ⟨pt '' V, ?_, OnePoint.isOpenEmbedding_coe.isOpenMap _ hVo, mem_image_of_mem _ hzV⟩
  rintro _ ⟨w, hw, rfl⟩
  exact Wid.N11_3Fin.mem_band (hV hw).1 (hV hw).2

/-! ### Common boundary points -/

/-- `x` and `y` are the same boundary point of `O` in the two charts, of level `< R`. -/
def Ac (A : Rdr k B cL cR F E g τ) (A' : Rdr k B' cL cR F' E' g' τ') (O : Set ℂ) (l R x y : ℝ) : Prop :=
  ∃ (p : ℂ) (𝒰 : Ultrafilter ℂ), |Real.log ‖p‖ - l| < R ∧ p ≠ 0 ∧ (𝒰 : Filter ℂ) ≤ 𝓝[O] p ∧ Tendsto A.M 𝒰 (𝓝 (x : ℂ)) ∧ Tendsto A'.M 𝒰 (𝓝 (y : ℂ))

variable {A : Rdr k B cL cR F E g τ} {A' : Rdr k B' cL cR F' E' g' τ'} {x y : ℝ}

theorem Ac.symm (h : Ac A A' O l R x y) : Ac A' A O l R y x := by
  obtain ⟨p, 𝒰, h1, h2, h3, h4, h5⟩ := h
  exact ⟨p, 𝒰, h1, h2, h3, h5, h4⟩

omit [Tall] in
theorem cl_pt {z : ℂ} (h : z ∈ closure O) : pt z ∈ closure (pt '' O) :=
  image_closure_subset_closure_image pt_open.continuous (mem_image_of_mem _ h)

/-- What `core` gives at a common boundary point. -/
theorem Ac.core (h : Ac A A' O l R x y) (hc : Com O A.Q A'.Q l R) : A.Λ x = A'.Λ y ∧ A.Λ x ∈ closure (pt '' O) ∧
    ∃ ρ > 0, ∃ f : ℝ → ℝ, f x = y ∧ ContinuousOn f (Ioo (x - ρ) (x + ρ)) ∧ StrictMonoOn f (Ioo (x - ρ) (x + ρ)) ∧
      (∀ ζ ∈ ball (x : ℂ) ρ ∩ H, A.Z ζ ∈ O) ∧ ∀ x' ∈ Ioo (x - ρ) (x + ρ), Tendsto (fun ζ => A'.M (A.Z ζ)) (𝓝[H] (x' : ℂ)) (𝓝[H] (f x' : ℂ)) ∧
        A'.Λ (f x') = A.Λ x' ∧ ∃ z, A.Λ x' = pt z ∧ z ∈ closure O ∧ |Real.log ‖z‖ - l| < R ∧ z ≠ 0 := by
  obtain ⟨p, 𝒰, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨-, ρ, hρ, f, f1, f2, f3, f4, f5⟩ := N11_4Sdm.core A A' hc h1 h2 h3 h4 h5
  obtain ⟨-, b1, z, b2, b3, -⟩ := f5 x ⟨by linarith, by linarith⟩
  exact ⟨by rw [← b1, f1], by rw [b2]; exact cl_pt b3, ρ, hρ, f, f1, f2, f3, f4, f5⟩

/-- The first kind: the rest of the stroke does not touch the component. -/
theorem none_of (hc : Com O A.Q A'.Q l R) (hr : ∀ z ∈ closure O, z ≠ 0 → |Real.log ‖z‖ - l| < R → pt z ∈ g.region → z ∈ O)
    (hd : Disjoint (pt '' O) τ.trace) (h : Ac A A' O l R x y) (hx : x ∉ A.Bad) : x ∉ A.L ∪ A.R := fun hs => by
  obtain ⟨-, -, ρ, hρ, f, -, -, -, -, f5⟩ := h.core hc
  obtain ⟨x', h1, h2, h3, h4⟩ := A.inner x hx hs ρ hρ
  have h5 := abs_lt.1 h2
  obtain ⟨-, -, z, e, b1, b2, b3⟩ := f5 x' ⟨by linarith [h5.1], by linarith [h5.2]⟩
  rw [e] at h4
  exact disjoint_left.1 hd (mem_image_of_mem _ (hr z b1 b3 b2 h4)) (e ▸ A.onτ x' h1 h3)

omit [Tall] in
theorem avoid {F : Set ℝ} (hF : F.Finite) {a b : ℝ} (h : a < b) : ∃ a' b' : ℝ, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ ∀ x ∈ Ioo a' b', x ∉ F := by
  obtain ⟨x, h1, h2⟩ := ((Ioo_infinite h).sdiff hF).nonempty
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.sdiff hF.isClosed) x ⟨h1, h2⟩
  have h3 : ∀ y ∈ Ioo x (x + r), y ∈ Ioo a b \ F := fun y hy => hb (by rw [mem_ball, Real.dist_eq, abs_of_pos] <;> linarith [hy.1, hy.2])
  refine ⟨x, min b (x + r), h1.1.le, lt_min h1.2 (by linarith), min_le_left _ _, fun y hy => (h3 y ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩).2⟩

omit [Tall] in
/-- An interval round a point of an open set. -/
theorem near_iv {U : Set ℝ} (hU : IsOpen U) {x a b : ℝ} (hx : x ∈ U) (h : x ∈ Ioo a b) : ∃ a' b' : ℝ, a ≤ a' ∧ a' < x ∧ x < b' ∧ b' ≤ b ∧ Ioo a' b' ⊆ U := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (hU.inter isOpen_Ioo) x ⟨hx, h⟩
  refine ⟨max a (x - r), min b (x + r), le_max_left _ _, max_lt h.1 (by linarith), lt_min h.2 (by linarith), min_le_left _ _, fun y hy => (hb ?_).1⟩
  rw [mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hy.1, hy.2, le_max_right a (x - r), min_le_right b (x + r)]

theorem Rdr.cont (A : Rdr k B cL cR F E g τ) : Continuous A.Λ := land_cont A.land

/-- On an interval of strand points there is one on which the points are inner points. -/
theorem inn_iv (A : Rdr k B cL cR F E g τ) {a b : ℝ} (hab : a < b) (hs : Ioo a b ⊆ A.L ∪ A.R) : ∃ a' b' : ℝ, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧
    ∀ x ∈ Ioo a' b', x ∉ A.Bad ∧ A.Λ x ∈ g.region ∧ A.Λ x ≠ A.ep := by
  obtain ⟨a₁, b₁, h1, h2, h3, h4⟩ := avoid A.Bad.finite_toSet hab
  obtain ⟨x₀, h5, h6⟩ := exists_between h2
  obtain ⟨x, -, k1, -, k2⟩ := A.inner x₀ (h4 x₀ ⟨h5, h6⟩) (hs ⟨h1.trans_lt h5, h6.trans_le h3⟩) (min (x₀ - a₁) (b₁ - x₀)) (lt_min (by linarith) (by linarith))
  have k3 := abs_lt.1 k1
  obtain ⟨a₂, b₂, c1, c2, c3, c4, c5⟩ := near_iv (A.gop.preimage A.cont) (x := x) (a := a₁) (b := b₁) k2
    ⟨by linarith [k3.1, min_le_left (x₀ - a₁) (b₁ - x₀)], by linarith [k3.2, min_le_right (x₀ - a₁) (b₁ - x₀)]⟩
  obtain ⟨z, hz, hz'⟩ := A.thn A.ep a₂ b₂ (c2.trans c3)
  obtain ⟨a', b', d1, d2, d3, d4, d5⟩ := near_iv ((isOpen_compl_singleton (x := A.ep)).preimage A.cont) (x := z) hz' hz
  exact ⟨a', b', h1.trans (c1.trans d1), d2.trans d3, d4.trans (c4.trans h3), fun y hy =>
    have h7 : y ∈ Ioo a₂ b₂ := ⟨d1.trans_lt hy.1, hy.2.trans_le d4⟩
    ⟨h4 y ⟨c1.trans_lt h7.1, h7.2.trans_le c4⟩, c5 h7, d5 hy⟩⟩

/-- The same for the second chord, read through the change of the charts. -/
theorem zoom (A' : Rdr k B' cL cR F' E' g' τ') {Λ : ℝ → Sph} {G : Set ℝ} (hG : G.Finite) {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Ioo a b))
    (hm : StrictMonoOn f (Ioo a b)) (hΛ : ∀ x ∈ Ioo a b, A'.Λ (f x) = Λ x) (hs : ∀ x ∈ Ioo a b, f x ∈ A'.L ∪ A'.R) :
    ∃ a' b' : ℝ, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ ∀ x ∈ Ioo a' b', x ∉ G ∧ f x ∉ A'.Bad ∧ Λ x ∈ g'.region ∧ Λ x ≠ A'.ep := by
  obtain ⟨c, h1, h2⟩ := exists_between hab
  obtain ⟨d, h3, h4⟩ := exists_between h2
  have hc : c ∈ Ioo a b := ⟨h1, h2⟩
  have hd : d ∈ Ioo a b := ⟨h1.trans h3, h4⟩
  have hsub : Icc c d ⊆ Ioo a b := fun x hx => ⟨h1.trans_le hx.1, hx.2.trans_lt h4⟩
  have hiv : ∀ y ∈ Ioo (f c) (f d), ∃ x ∈ Ioo c d, f x = y := fun y hy => by
    obtain ⟨x, hx, e⟩ := intermediate_value_Ioo h3.le (hf.mono hsub) hy
    exact ⟨x, hx, e⟩
  obtain ⟨p, q, k1, k2, k3, k4⟩ := inn_iv A' (hm hc hd h3) fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hiv y hy
    exact hs x (hsub (Ioo_subset_Icc_self hx))
  have hiv' : ∀ y ∈ Icc p q, ∃ x ∈ Icc c d, f x = y := fun y hy => by
    obtain ⟨x, hx, e⟩ := intermediate_value_Icc h3.le (hf.mono hsub) ⟨k1.trans hy.1, hy.2.trans k3⟩
    exact ⟨x, hx, e⟩
  obtain ⟨p', hp', ep⟩ := hiv' p ⟨le_rfl, k2.le⟩
  obtain ⟨q', hq', eq⟩ := hiv' q ⟨k2.le, le_rfl⟩
  have hpq : p' < q' := (hm.lt_iff_lt (hsub hp') (hsub hq')).1 (by rw [ep, eq]; exact k2)
  obtain ⟨a', b', c1, c2, c3, c4⟩ := avoid hG hpq
  refine ⟨a', b', (h1.trans_le hp'.1).le.trans c1, c2, c3.trans (hq'.2.trans_lt h4).le, fun x hx => ?_⟩
  have hx1 : x ∈ Ioo p' q' := ⟨c1.trans_lt hx.1, hx.2.trans_le c3⟩
  have hx2 : x ∈ Ioo a b := ⟨(h1.trans_le hp'.1).trans hx1.1, hx1.2.trans (hq'.2.trans_lt h4)⟩
  obtain ⟨e1, e2⟩ := k4 (f x) ⟨by rw [← ep]; exact hm (hsub hp') hx2 hx1.1, by rw [← eq]; exact hm hx2 (hsub hq') hx1.2⟩
  exact ⟨c4 x hx, e1, by rw [← hΛ x hx2]; exact e2⟩

omit [Tall] in
theorem match_symm {Z : Region} (h : OrderedMatch Z τ τ') : OrderedMatch Z τ' τ := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u.symm, fun t ht => ?_⟩
  have := hu (u.symm t) (by rw [u.apply_symm_apply]; exact ht.symm)
  rw [u.apply_symm_apply] at this
  exact this.symm

omit [Tall] in
/-- The two curves at the times which belong together. -/
theorem match_run {Z : Region} {u : unitInterval ≃o unitInterval} (hu : ∀ t : unitInterval, τ.rep t ∈ Z ∨ τ'.rep (u t) ∈ Z → τ.rep t = τ'.rep (u t))
    {s : ℝ} (hs : s ∈ unitInterval) (h : τ.run s ∈ Z ∨ τ'.run (u ⟨s, hs⟩) ∈ Z) : τ'.run (u ⟨s, hs⟩) = τ.run s := by
  have := hu ⟨s, hs⟩ (h.imp (fun h => by rw [← N17_2Chart.run_coe]; exact h) (fun h => by rw [← N17_2Chart.run_coe]; exact h))
  rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe] at this
  exact this.symm

omit [Tall] in
theorem match_trace {Z : Region} (h : OrderedMatch Z τ τ') {p : Sph} (hp : p ∈ Z) (ht : p ∈ τ'.trace) : p ∈ τ.trace := by
  obtain ⟨u, hu⟩ := match_symm h
  obtain ⟨s, hs, rfl⟩ := ht
  have h1 := hu ⟨s, hs⟩ (Or.inl (by rw [← N17_2Chart.run_coe]; exact hp))
  rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe] at h1
  rw [show τ'.run s = _ from h1]
  exact mem_image_of_mem _ (u ⟨s, hs⟩).2

omit [Tall] in
/-- A neighbourhood of a common boundary point which goes to strand points of the second chord. -/
theorem to_strand {f : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hf : ContinuousOn f (Ioo (x - ρ) (x + ρ))) {U : Set ℝ} (hU : IsOpen U) (hx : f x ∈ U) :
    ∃ a b : ℝ, x - ρ ≤ a ∧ a < x ∧ x < b ∧ b ≤ x + ρ ∧ ∀ x' ∈ Ioo a b, f x' ∈ U := by
  have h1 := hf.isOpen_inter_preimage isOpen_Ioo hU
  have hx₀ : x ∈ Ioo (x - ρ) (x + ρ) := ⟨by linarith, by linarith⟩
  obtain ⟨a, b, c1, c2, c3, c4, c5⟩ := near_iv h1 ⟨hx₀, hx⟩ hx₀
  exact ⟨a, b, c1, c2, c3, c4, fun x' hx' => (c5 hx').2⟩

/-- **A point which is seen in the first chord is seen in the second one.** -/
theorem no_cross (hc : Com O A.Q A'.Q l R) (hm : OrderedMatch (closure (pt '' O)) τ τ') (h : Ac A A' O l R x y)
    (hx : x ∉ A.Bad) (hs : x ∈ A.S) : y ∉ A'.L ∪ A'.R := fun hs' => by
  obtain ⟨-, -, ρ, hρ, f, f1, f2, f3, -, f5⟩ := h.core hc
  obtain ⟨a, b, b1, b2, b3, b4, b5⟩ := to_strand hρ f2 (A'.opL.union A'.opR) (f1.symm ▸ hs')
  -- the side on which all points are seen
  obtain ⟨a₁, b₁, c1, c2, c3, c4⟩ : ∃ a₁ b₁ : ℝ, a ≤ a₁ ∧ a₁ < b₁ ∧ b₁ ≤ b ∧ ∀ x' ∈ Ioo a₁ b₁, x' ∉ A.Bad → x' ∈ A.S := by
    rcases lt_or_gt_of_ne (A.v0 x hx hs) with h1 | h1
    · refine ⟨a, x, le_rfl, b2, b3.le, fun x' hx' hb => (A.cover x' hb).resolve_right fun h2 => ?_⟩
      exact absurd ((A.sgn x hx x' hb hs h2).1 h1) hx'.2.not_gt
    · refine ⟨x, b, b2.le, b3, le_rfl, fun x' hx' hb => (A.cover x' hb).resolve_right fun h2 => ?_⟩
      exact absurd ((A.sgn x hx x' hb hs h2).2 h1) hx'.1.not_gt
  have hsub : Ioo a₁ b₁ ⊆ Ioo (x - ρ) (x + ρ) := fun z hz => ⟨(b1.trans c1).trans_lt hz.1, hz.2.trans_le (c3.trans b4)⟩
  obtain ⟨a₂, b₂, d1, d2, d3, d4⟩ := zoom A' (Λ := A.Λ) A.Bad.finite_toSet c2 (f2.mono hsub) (f3.mono hsub) (fun x' hx' => (f5 x' (hsub hx')).2.1)
    fun x' hx' => b5 x' ⟨c1.trans_lt hx'.1, hx'.2.trans_le c3⟩
  obtain ⟨x', e1, e2⟩ := A.thin a₂ b₂ d2 fun x' hx' => c4 x' ⟨d1.trans_lt hx'.1, hx'.2.trans_le d3⟩
  have e3 : x' ∈ Ioo a₁ b₁ := ⟨d1.trans_lt e1.1, e1.2.trans_le d3⟩
  obtain ⟨-, e4, z, e5, e6, -⟩ := f5 x' (hsub e3)
  obtain ⟨-, k1, k2, k3⟩ := d4 x' e1
  have hcl : A.Λ x' ∈ closure (pt '' O) := e5 ▸ cl_pt e6
  obtain ⟨u, hu⟩ := hm
  rcases e2 with e2 | ⟨s, hs, m, hm, s', hs', g1, g2, g3, g4, g5⟩
  · refine e2 (match_trace ⟨u, hu⟩ hcl ?_)
    rw [← e4]; exact A'.onτ _ k1 (b5 x' ⟨c1.trans_lt e3.1, e3.2.trans_le c3⟩)
  · have r1 := match_run hu hs (Or.inl (g3 ▸ hcl))
    have r2 := match_run hu hs' (Or.inl (g4 ▸ hcl))
    have r3 := A'.fib _ k2 k3 _ (u ⟨s, hs⟩).2 _ (u ⟨m, hm⟩).2 _ (u ⟨s', hs'⟩).2 (u.monotone (Subtype.mk_le_mk.2 g1.le)) (u.monotone (Subtype.mk_le_mk.2 g2.le))
      (r1.trans g3) (r2.trans g4)
    exact g5 ((match_run hu hm (Or.inr (by rw [r3]; exact hcl))).symm.trans r3)

/-- **Left does not go to right.** -/
theorem no_swap (hc : Com O A.Q A'.Q l R) (hm : OrderedMatch (closure (pt '' O)) τ τ') (h : Ac A A' O l R x y) (hs : x ∈ A.L) : y ∉ A'.R := fun hs' => by
  obtain ⟨-, -, ρ, hρ, f, f1, f2, f3, -, f5⟩ := h.core hc
  obtain ⟨a, b, b1, b2, b3, b4, b5⟩ := to_strand hρ f2 A'.opR (f1.symm ▸ hs')
  obtain ⟨a₁, b₁, c1, c2, c3, c4, c5⟩ := near_iv A.opL hs ⟨b2, b3⟩
  have hsub : Ioo a₁ b₁ ⊆ Ioo (x - ρ) (x + ρ) := fun z hz => ⟨(b1.trans c1).trans_lt hz.1, hz.2.trans_le (c4.trans b4)⟩
  obtain ⟨a₂, b₂, d1, d2, d3, d4⟩ := zoom A' (Λ := A.Λ) A.Bad.finite_toSet (c2.trans c3) (f2.mono hsub) (f3.mono hsub)
    (fun x' hx' => (f5 x' (hsub hx')).2.1) fun x' hx' => Or.inr (b5 x' ⟨c1.trans_lt hx'.1, hx'.2.trans_le c4⟩)
  have hsub2 : Ioo a₂ b₂ ⊆ Ioo a₁ b₁ := fun z hz => ⟨d1.trans_lt hz.1, hz.2.trans_le d3⟩
  obtain ⟨a₃, b₃, e1, e2, e3, e4⟩ := inn_iv A d2 fun x' hx' => Or.inl (c5 (hsub2 hx'))
  obtain ⟨x₁, g1, g2⟩ := exists_between e2
  obtain ⟨x₂, g3, g4⟩ := exists_between g2
  have m3 : ∀ z ∈ Ioo a₃ b₃, z ∈ Ioo a₂ b₂ := fun z hz => ⟨e1.trans_lt hz.1, hz.2.trans_le e3⟩
  have m1 : x₁ ∈ Ioo a₃ b₃ := ⟨g1, g2⟩
  have m2 : x₂ ∈ Ioo a₃ b₃ := ⟨g1.trans g3, g4⟩
  obtain ⟨u, hu⟩ := hm
  have key : ∀ z ∈ Ioo a₃ b₃, ∃ s, ∃ hs : s ∈ unitInterval, τ.run s = A.Λ z ∧ τ'.run (u ⟨s, hs⟩) = A'.Λ (f z) := fun z hz => by
    obtain ⟨s, h1, h2⟩ := A.onτ z (e4 z hz).1 (Or.inl (c5 (hsub2 (m3 z hz))))
    obtain ⟨-, h3, w, h4, h5, -⟩ := f5 z (hsub (hsub2 (m3 z hz)))
    exact ⟨s, h1, h2, by rw [match_run hu h1 (Or.inl (by rw [h2, h4]; exact cl_pt h5)), h2, h3]⟩
  have hR : ∀ z ∈ Ioo a₃ b₃, f z ∈ A'.R := fun z hz => b5 z ⟨c1.trans_lt (hsub2 (m3 z hz)).1, (hsub2 (m3 z hz)).2.trans_le c4⟩
  have hreg : ∀ z ∈ Ioo a₃ b₃, A'.Λ (f z) ∈ g'.region := fun z hz => by rw [(f5 z (hsub (hsub2 (m3 z hz)))).2.1]; exact (d4 z (m3 z hz)).2.2.1
  obtain ⟨s₁, h1, h2, h3⟩ := key x₁ m1
  obtain ⟨s₂, h1', h2', h3'⟩ := key x₂ m2
  have k1 := A.tL x₁ (e4 x₁ m1).1 x₂ (e4 x₂ m2).1 (c5 (hsub2 (m3 _ m1))) (c5 (hsub2 (m3 _ m2))) (e4 x₁ m1).2.1 (e4 x₂ m2).2.1 g3 s₁ h1 s₂ h1' h2 h2'
  have k2 := A'.tR _ (d4 x₁ (m3 _ m1)).2.1 _ (d4 x₂ (m3 _ m2)).2.1 (hR _ m1) (hR _ m2) (hreg _ m1) (hreg _ m2)
    (f3 (hsub (hsub2 (m3 _ m1))) (hsub (hsub2 (m3 _ m2))) g3) _ (u ⟨s₁, h1⟩).2 _ (u ⟨s₂, h1'⟩).2 h3 h3'
  exact lt_asymm (u.strictMono (Subtype.mk_lt_mk.2 k1)) k2

end IGBlueprint.Lib.Wid.N11_4Sdm
