import IGBlueprint.Lib.N11_4SdmRfl
import IGBlueprint.Lib.N11_4SdmDefs
import IGBlueprint.Lib.N11_4RnoTop

/-! # Node 11.4, seen twins: what one chord knows of the boundary of the component of the gate

`Rdr`: the component `Q` of the gate off the record, in a chart `M` onto the half-plane. A boundary point `x` of the chart is SEEN from the cut chord `g`
(at the point `v x` of the line, with the heights of `g`), or it lies on the left or on the right side of the rest `τ` of the stroke, in the order of the time.
`core`: at a common boundary point of two components the change of the charts has boundary values which increase. -/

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

/-- What one chord knows of the boundary of the component of the gate. -/
structure Rdr (k B cL cR : ℝ) (F : ℂ → ℂ) (E : ℂ → ℝ) (g : ChordData) (τ : Curve) where
  Q : Set ℂ
  M : ℂ → ℂ
  Pt : ℂ → ℂ
  la : ℂ → ℝ
  b : ℂ → ℝ
  Bad : Finset ℝ
  ht : ℝ → ℝ
  Z : ℂ → ℂ
  Λ : ℝ → Sph
  v : ℝ → ℝ
  S : Set ℝ
  L : Set ℝ
  R : Set ℝ
  gt : Gt Q M F Pt
  lft : Lft Pt la
  dat : Dat b B Bad ht
  mean : ∀ z ∈ box N11_1FinRail.J 0 Hh, mn (chi k) Pt b la z = E z
  QH : Q ⊆ H
  Zm : ∀ ζ ∈ H, Z ζ ∈ Q ∧ M (Z ζ) = ζ
  Zi : ∀ z ∈ Q, Z (M z) = z
  Zd : DifferentiableOn ℂ Z H
  gop : IsOpen g.region
  subg : ∀ z ∈ Q, pt z ∈ g.region
  land : ∀ x : ℝ, Tendsto (fun ζ => pt (Z ζ)) (𝓝[H] (x : ℂ)) (𝓝 (Λ x))
  thn : ∀ (p : Sph) (a b : ℝ), a < b → ∃ x ∈ Ioo a b, Λ x ≠ p
  cover : ∀ x ∉ Bad, x ∈ S ∨ x ∈ L ∨ x ∈ R
  opL : IsOpen L
  opR : IsOpen R
  sep : ∀ x ∈ L, x ∉ R
  -- the seen points
  vm : ∀ x ∉ Bad, x ∈ S → v x ∉ g.w.marks
  v0 : ∀ x ∉ Bad, x ∈ S → v x ≠ 0
  vG : ∀ x ∉ Bad, x ∈ S → g.f (realPt (v x)) = Λ x
  vh : ∀ x ∉ Bad, x ∈ S → ht x = g.w.heights k (v x)
  vb : ∀ x ∉ Bad, x ∈ S → Tendsto (fun ζ => InverseOn g.f half (pt (Z ζ))) (𝓝[H] (x : ℂ)) (𝓝 (realPt (v x)))
  vf : ∀ x ∉ Bad, x ∈ S → Tendsto (fun ξ => M (value (g.f ξ))) (𝓝[half ∩ {ξ | ∃ z ∈ Q, g.f ξ = pt z}] (realPt (v x))) (𝓝 (x : ℂ))
  vo : ∀ x ∉ Bad, ∀ x' ∉ Bad, x ∈ S → x' ∈ S → x < x' → v x < v x'
  -- the rest of the stroke does not run along a part of the boundary which is seen: it misses a point or comes to it twice
  thin : ∀ a b : ℝ, a < b → (∀ x ∈ Ioo a b, x ∉ Bad → x ∈ S) → ∃ x ∈ Ioo a b, Λ x ∉ τ.trace ∨
    ∃ s ∈ unitInterval, ∃ m ∈ unitInterval, ∃ s' ∈ unitInterval, s < m ∧ m < s' ∧ τ.run s = Λ x ∧ τ.run s' = Λ x ∧ τ.run m ≠ Λ x
  ep : Sph
  fib : ∀ p ∈ g.region, p ≠ ep → ∀ s ∈ unitInterval, ∀ m ∈ unitInterval, ∀ s' ∈ unitInterval, s ≤ m → m ≤ s' → τ.run s = p → τ.run s' = p → τ.run m = p
  -- the points on the rest of the stroke
  hL : ∀ x ∉ Bad, x ∈ L → ht x = cL
  hR : ∀ x ∉ Bad, x ∈ R → ht x = cR
  onτ : ∀ x ∉ Bad, x ∈ L ∪ R → Λ x ∈ τ.trace
  tL : ∀ x ∉ Bad, ∀ x' ∉ Bad, x ∈ L → x' ∈ L → Λ x ∈ g.region → Λ x' ∈ g.region → x < x' → ∀ s ∈ unitInterval, ∀ s' ∈ unitInterval, τ.run s = Λ x → τ.run s' = Λ x' → s < s'
  tR : ∀ x ∉ Bad, ∀ x' ∉ Bad, x ∈ R → x' ∈ R → Λ x ∈ g.region → Λ x' ∈ g.region → x < x' → ∀ s ∈ unitInterval, ∀ s' ∈ unitInterval, τ.run s = Λ x → τ.run s' = Λ x' → s' < s
  sgn : ∀ x ∉ Bad, ∀ x' ∉ Bad, x ∈ S → x' ∈ L ∪ R → (v x < 0 → x < x') ∧ (0 < v x → x' < x)
  inner : ∀ x ∉ Bad, x ∈ L ∪ R → ∀ ε > 0, ∃ x' ∉ Bad, |x' - x| < ε ∧ x' ∈ L ∪ R ∧ Λ x' ∈ g.region
  -- the rails
  rail : ∀ p : ℂ, p.re ∈ N11_1FinRail.J → (p.im = 0 ∨ p.im = Hh) → (Pt p).re ∉ Bad ∧ (Pt p).re ∈ S
  railh : ∀ p p' : ℂ, p.re ∈ N11_1FinRail.J → p'.re ∈ N11_1FinRail.J → (p.im = 0 ∨ p.im = Hh) → p.im = p'.im → ht (Pt p).re = ht (Pt p').re

/-- `O` is a component of the part of the levels `< R` in `D` and in `D'`. -/
structure Com (O D D' : Set ℂ) (l R : ℝ) : Prop where
  op : IsOpen O
  conn : IsPreconnected O
  sub : O ⊆ D
  sub' : O ⊆ D'
  lv : ∀ z ∈ O, |Real.log ‖z‖ - l| < R
  abs : ∀ K : Set ℂ, IsPreconnected K → K ⊆ D → (∀ z ∈ K, |Real.log ‖z‖ - l| < R) → (K ∩ O).Nonempty → K ⊆ O
  abs' : ∀ K : Set ℂ, IsPreconnected K → K ⊆ D' → (∀ z ∈ K, |Real.log ‖z‖ - l| < R) → (K ∩ O).Nonempty → K ⊆ O

omit [Tall] in
theorem Com.symm {O D D' : Set ℂ} {l R : ℝ} (h : Com O D D' l R) : Com O D' D l R := ⟨h.op, h.conn, h.sub', h.sub, h.lv, h.abs', h.abs⟩

omit [Tall] in
/-- A limit point of `O` in `D'`, of level `< R`, is in `O`. -/
theorem Com.pull {O D D' : Set ℂ} {l R : ℝ} (h : Com O D D' l R) (hD : IsOpen D') {z : ℂ} (hz : z ∈ D') (h0 : z ≠ 0) (hl : |Real.log ‖z‖ - l| < R)
    (hc : z ∈ closure O) : z ∈ O := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hD z hz
  obtain ⟨r', hr', hb'⟩ := Metric.mem_nhds_iff.1 ((lvl_cont (l := l) h0).eventually (gt_mem_nhds hl))
  obtain ⟨w, h1, h2⟩ := mem_closure_iff.1 hc _ (isOpen_ball (x := z) (ε := min r r')) (mem_ball_self (lt_min hr hr'))
  exact h.abs' (ball z (min r r')) (convex_ball _ _).isPreconnected (fun w hw => hb (ball_subset_ball (min_le_left _ _) hw))
    (fun w hw => hb' (ball_subset_ball (min_le_right _ _) hw)) ⟨w, h1, h2⟩ (mem_ball_self (lt_min hr hr'))

variable {k B B' cL cR l R : ℝ} {F F' : ℂ → ℂ} {E E' : ℂ → ℝ} {g g' : ChordData} {τ τ' : Curve} {O : Set ℂ}

theorem Rdr.up (A : Rdr k B cL cR F E g τ) {z : ℂ} (hz : z ∈ A.Q) : A.M z ∈ H := A.gt.ch.up z hz

/-- **The change of the charts at a common boundary point.** -/
theorem core (A : Rdr k B cL cR F E g τ) (A' : Rdr k B' cL cR F' E' g' τ') (h : Com O A.Q A'.Q l R) {p : ℂ} (hl : |Real.log ‖p‖ - l| < R) (hp0 : p ≠ 0)
    {𝒰 : Ultrafilter ℂ} (h𝒰 : (𝒰 : Filter ℂ) ≤ 𝓝[O] p) {x y : ℝ} (hx : Tendsto A.M 𝒰 (𝓝 (x : ℂ))) (hy : Tendsto A'.M 𝒰 (𝓝 (y : ℂ))) :
    A.Λ x = pt p ∧ ∃ ρ > 0, ∃ f : ℝ → ℝ, f x = y ∧ ContinuousOn f (Ioo (x - ρ) (x + ρ)) ∧ StrictMonoOn f (Ioo (x - ρ) (x + ρ)) ∧
      (∀ ζ ∈ ball (x : ℂ) ρ ∩ H, A.Z ζ ∈ O) ∧ ∀ x' ∈ Ioo (x - ρ) (x + ρ), Tendsto (fun ζ => A'.M (A.Z ζ)) (𝓝[H] (x' : ℂ)) (𝓝[H] (f x' : ℂ)) ∧
        A'.Λ (f x') = A.Λ x' ∧ ∃ z, A.Λ x' = pt z ∧ z ∈ closure O ∧ |Real.log ‖z‖ - l| < R ∧ z ≠ 0 := by
  have hO : ∀ᶠ z in (𝒰 : Filter ℂ), z ∈ O := h𝒰 self_mem_nhdsWithin
  have k2 : Tendsto A.M 𝒰 (𝓝[H] (x : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨hx, hO.mono fun z hz => A.up (h.sub hz)⟩
  have e0 : A.Λ x = pt p := by
    refine tendsto_nhds_unique ((A.land x).comp k2) (Tendsto.congr' ?_ (pt_open.continuous.continuousAt.tendsto.comp (h𝒰.trans nhdsWithin_le_nhds)))
    filter_upwards [hO] with z hz
    show pt z = pt (A.Z (A.M z)); rw [A.Zi z (h.sub hz)]
  refine ⟨e0, ?_⟩
  have hZx : Tendsto A.Z (𝓝[H] (x : ℂ)) (𝓝 p) := lim_pt.1 (e0 ▸ A.land x)
  obtain ⟨R₁, hR₁, hR₁'⟩ := exists_between hl
  have hp2 : 0 < ‖p‖ / 2 := by positivity
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhdsWithin_iff.1 ((hZx.eventually ((lvl_cont (l := l) hp0).eventually (gt_mem_nhds hR₁))).and
    (hZx.eventually (closedBall_mem_nhds _ hp2)))
  have hb1 : ∀ ζ ∈ ball (x : ℂ) r ∩ H, |Real.log ‖A.Z ζ‖ - l| < R₁ := fun ζ hζ => (hb hζ).1
  have hb2 : ∀ ζ ∈ ball (x : ℂ) r ∩ H, A.Z ζ ∈ closedBall p (‖p‖ / 2) := fun ζ hζ => (hb hζ).2
  have hZO : ∀ ζ ∈ ball (x : ℂ) r ∩ H, A.Z ζ ∈ O := fun ζ hζ => by
    refine h.abs (A.Z '' (ball (x : ℂ) r ∩ H)) ?_ ?_ ?_ ?_ (mem_image_of_mem _ hζ)
    · exact ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _ (A.Zd.continuousOn.mono inter_subset_right)
    · rintro _ ⟨w, hw, rfl⟩; exact (A.Zm w hw.2).1
    · rintro _ ⟨w, hw, rfl⟩; exact (hb1 w hw).trans hR₁'
    · obtain ⟨z, h1, h2, h3⟩ := (hO.and ((hx.eventually (ball_mem_nhds _ hr)).and (hO.mono fun z hz => A.up (h.sub hz)))).exists
      exact ⟨z, ⟨A.M z, ⟨h2, h3⟩, A.Zi z (h.sub h1)⟩, h1⟩
  have hev : ∀ {x' : ℝ}, x' ∈ Ioo (x - r) (x + r) → ∀ᶠ ζ in 𝓝[H] (x' : ℂ), ζ ∈ ball (x : ℂ) r ∩ H := fun {x'} hx' =>
    inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ballR.2 hx'))) self_mem_nhdsWithin
  have hnb : ∀ x : ℝ, (𝓝[H] (x : ℂ)).NeBot := fun x => N4_5X.nhdsWithin_QH_neBot x
  -- the points of the boundary near `x`
  have hz : ∀ x' ∈ Ioo (x - r) (x + r), ∃ z, A.Λ x' = pt z ∧ z ∈ closure O ∧ |Real.log ‖z‖ - l| < R ∧ z ≠ 0 := fun x' hx' => by
    have := hnb x'
    obtain ⟨𝒱, h𝒱⟩ := Ultrafilter.exists_le (𝓝[H] (x' : ℂ))
    have h1 := h𝒱 (hev hx')
    obtain ⟨z, h2, h3⟩ := (isCompact_closedBall p (‖p‖ / 2)).ultrafilter_le_nhds (𝒱.map A.Z) (le_principal_iff.2 (mem_map.2 (by
      filter_upwards [h1] with ζ hζ using hb2 ζ hζ)))
    have h3' : Tendsto A.Z 𝒱 (𝓝 z) := h3
    have hz0 : z ≠ 0 := fun e => by
      rw [e, mem_closedBall, dist_eq_norm, zero_sub, norm_neg] at h2; linarith [norm_pos_iff.2 hp0]
    refine ⟨z, tendsto_nhds_unique ((A.land x').mono_left h𝒱) (lim_pt.2 h3'), ?_, ?_, hz0⟩
    · exact mem_closure_of_tendsto h3' (by filter_upwards [h1] with ζ hζ using hZO ζ hζ)
    · refine lt_of_le_of_lt (le_of_tendsto ((lvl_cont (l := l) hz0).tendsto.comp h3') ?_) hR₁'
      filter_upwards [h1] with ζ hζ using (hb1 ζ hζ).le
  set ψ : ℂ → ℂ := fun ζ => A'.M (A.Z ζ) with hψ
  have hψu : ∀ ζ ∈ ball (x : ℂ) r ∩ H, 0 < (ψ ζ).im := fun ζ hζ => A'.up (h.sub' (hZO ζ hζ))
  have hψi : ∀ ζ ∈ ball (x : ℂ) r ∩ H, A'.Z (ψ ζ) = A.Z ζ := fun ζ hζ => A'.Zi _ (h.sub' (hZO ζ hζ))
  -- the limit points are real
  have claim : ∀ x' ∈ Ioo (x - r) (x + r), ∀ 𝒱 : Ultrafilter ℂ, (𝒱 : Filter ℂ) ≤ 𝓝[H] (x' : ℂ) → ∀ y' : ℂ, Tendsto ψ 𝒱 (𝓝 y') →
      ∃ t : ℝ, A'.Λ t = A.Λ x' ∧ y' = (t : ℂ) := fun x' hx' 𝒱 h𝒱 y' hy' => by
    have h1 := h𝒱 (hev hx')
    obtain ⟨z, c1, c2, c3, c4⟩ := hz x' hx'
    have h2 : Tendsto A.Z 𝒱 (𝓝 z) := lim_pt.1 (c1 ▸ (A.land x').mono_left h𝒱)
    have h3 : 0 ≤ y'.im := ge_of_tendsto ((Complex.continuous_im.tendsto y').comp hy') (by filter_upwards [h1] with ζ hζ using (hψu ζ hζ).le)
    rcases h3.lt_or_eq with h4 | h4
    · exfalso
      have h5 : ContinuousAt A'.Z y' := (A'.Zd.differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds h4)).continuousAt
      have h6 : A'.Z y' = z := tendsto_nhds_unique (h5.tendsto.comp hy') (h2.congr' (by filter_upwards [h1] with ζ hζ using (hψi ζ hζ).symm))
      have h7 : z ∈ O := h.pull A'.gt.ch.op (h6 ▸ (A'.Zm y' h4).1) c4 c3 c2
      have h8 : ContinuousAt A.M z := (A.gt.ch.diff.differentiableAt (A.gt.ch.op.mem_nhds (h.sub h7))).continuousAt
      have h9 : A.M z = (x' : ℂ) := tendsto_nhds_unique (h8.tendsto.comp h2) (Tendsto.congr' (by
        filter_upwards [h1] with ζ hζ using ((A.Zm ζ hζ.2).2).symm) (show Tendsto (fun ζ : ℂ => ζ) 𝒱 (𝓝 (x' : ℂ)) from h𝒱.trans nhdsWithin_le_nhds))
      have h10 : 0 < (A.M z).im := A.up (h.sub h7)
      rw [h9] at h10; simp at h10
    · have e : y' = ((y'.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h4])
      refine ⟨y'.re, ?_, e⟩
      have h5 : Tendsto ψ 𝒱 (𝓝[H] ((y'.re : ℝ) : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨e ▸ hy', by filter_upwards [h1] with ζ hζ using hψu ζ hζ⟩
      exact tendsto_nhds_unique ((A'.land _).comp h5) (((A.land x').mono_left h𝒱).congr' (by
        filter_upwards [h1] with ζ hζ
        show pt (A.Z ζ) = pt (A'.Z (ψ ζ)); rw [hψi ζ hζ]))
  have hψd : DifferentiableOn ℂ ψ (ball (x : ℂ) r ∩ H) := A'.gt.ch.diff.comp (A.Zd.mono inter_subset_right) fun ζ hζ => h.sub' (hZO ζ hζ)
  have hx₀ : x ∈ Ioo (x - r) (x + r) := ⟨by linarith, by linarith⟩
  have h0 : Tendsto ψ (𝓝[H] (x : ℂ)) (𝓝 (y : ℂ)) := by
    have h1 : Tendsto (fun z => ψ (A.M z)) 𝒰 (𝓝 (y : ℂ)) := Tendsto.congr' (by
      filter_upwards [hO] with z hz
      show A'.M z = A'.M (A.Z (A.M z)); rw [A.Zi z (h.sub hz)]) hy
    exact lim_thin hr hψd.continuousOn (T := {t | A'.Λ t = A.Λ x}) (A'.thn _) (claim x hx₀) (𝒰 := map A.M 𝒰) k2 h1
  obtain ⟨ρ, hρ, hρr, f, f1, f2, f3, f4⟩ := grow hr hψd (fun a ha b hb e => by
      have h1 : A.Z a = A.Z b := by rw [← hψi a ha, ← hψi b hb, e]
      rw [← (A.Zm a ha.2).2, h1, (A.Zm b hb.2).2]) hψu h0 fun x' hx' => ⟨{t | A'.Λ t = A.Λ x'}, A'.thn _, claim x' hx'⟩
  refine ⟨ρ, hρ, f, f1, f2, f3, fun ζ hζ => hZO ζ ⟨ball_subset_ball hρr hζ.1, hζ.2⟩, fun x' hx' => ?_⟩
  have hx'' : x' ∈ Ioo (x - r) (x + r) := ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  refine ⟨f4 x' hx', ?_, hz x' hx''⟩
  have := hnb x'
  exact tendsto_nhds_unique ((A'.land _).comp (f4 x' hx')) ((A.land x').congr' (by
    filter_upwards [hev hx''] with ζ hζ
    show pt (A.Z ζ) = pt (A'.Z (ψ ζ)); rw [hψi ζ hζ]))

end IGBlueprint.Lib.Wid.N11_4Sdm
