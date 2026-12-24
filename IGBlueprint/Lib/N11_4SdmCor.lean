import IGBlueprint.Lib.N11_4SdmBse
import IGBlueprint.Lib.N11_4SdmTwn

/-! # Node 11.4, seen twins: the reading of the boundary of one component

`Base.exists_rdr`: a chord with a path, a rim and a gate has a reading `Rdr`. It is used for the whole record and for a cut one. -/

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

variable {k B cL cR : ℝ} {g : ChordData} {a : Stage} {T : ℝ≥0∞} {S : Set ℂ} {m : ℂ → ℝ} {Y : ℂ → ℂ} {b l lf : ℂ → ℝ} {Bad : Finset ℝ}
  {ht : ℝ → ℝ} {G : ℝ → Sph} {θ : ℝ → ℝ≥0} {L R : Set ℝ} {p : ℂ → ℂ} {κ : ℝ≥0 → ℝ} {τ : Curve} {F : ℂ → ℂ} {E : ℂ → ℝ}

namespace Base

variable (h : Base k B cL cR g a T S m Y b l Bad ht G θ L R p lf κ τ F E)
include h

theorem inv_S {ζ : ℂ} (hζ : ζ ∈ H) : invFunOn Y S ζ ∈ S ∧ Y (invFunOn Y S ζ) = ζ :=
  ⟨invFunOn_mem (h.rim.side.bij.surjOn hζ), invFunOn_eq (h.rim.side.bij.surjOn hζ)⟩

theorem nc_S {z : ℂ} (hz : z ∈ fc g '' S) : nc g z ∈ S := by
  obtain ⟨w, hw, rfl⟩ := hz
  rwa [h.good.nc_fc (h.S_H hw)]

theorem Q_dm : fc g '' S ⊆ dm g := image_mono h.S_H

/-- The chart of the picture of the component. -/
theorem cht : Cht (fc g '' S) (Y ∘ nc g) where
  op := (QuantumZipper.CA.univalentOPH h.S_open ((h.good.fc_diff).mono h.S_H) ((h.good.fc_inj).mono h.S_H)).open_target
  diff := h.rim.side.diff.comp ((h.good.nc_cht).diff.mono h.Q_dm) fun z hz => h.nc_S hz
  inj z hz w hw e := (h.good.nc_cht).inj (h.Q_dm hz) (h.Q_dm hw) (h.rim.side.bij.injOn (h.nc_S hz) (h.nc_S hw) e)
  up z hz := h.rim.side.bij.mapsTo (h.nc_S hz)
  prop K hK hKc := by
    have h2 := inv_diff h.S_open h.rim.side.diff h.rim.side.bij.injOn
    rw [show Y '' S = H from h.rim.side.bij.image_eq] at h2
    refine ⟨fc g '' (invFunOn Y S '' K), image_mono (by rintro _ ⟨v, hv, rfl⟩; exact (h.inv_S (hK hv)).1), ?_, fun z hz hzK => ?_⟩
    · refine (hKc.image_of_continuousOn (h2.continuousOn.mono hK)).image_of_continuousOn ((h.good.fc_diff).continuousOn.mono ?_)
      rintro _ ⟨v, hv, rfl⟩; exact h.S_H (h.inv_S (hK hv)).1
    · exact ⟨_, mem_image_of_mem _ hzK, by
        rw [show invFunOn Y S ((Y ∘ nc g) z) = nc g z from inv_Y h.rim (h.nc_S hz), fc_nc (h.Q_dm hz)]⟩

theorem p_real {z : ℂ} (h1 : z.re ∈ N11_1FinRail.J) (h2 : z.im = 0 ∨ z.im = Hh) : p z = (((p z).re : ℝ) : ℂ) :=
  Complex.ext rfl (by rw [Complex.ofReal_im]; exact h.rail.real z h1 h2)

/-- **The gate in the chart of the component.** -/
theorem exists_Pt : ∃ Pt : ℂ → ℂ, Rail Pt ∧ EqOn Pt (Y ∘ p) (box N11_1FinRail.J 0 Hh) ∧ Lft Pt fun z => l (p z) + lf z := by
  have hs := h.rim.side
  have hfree : ∀ z : ℂ, z.re ∈ N11_1FinRail.J → (z.im = 0 ∨ z.im = Hh) → _ := fun z h1 h2 =>
    hs.free (p z).re (by
      rw [← h.p_real h1 h2]
      have h3 : p z ∈ closure (p '' box N11_1FinRail.J 0 Hh) := ((h.rail.cont z (rail_tall h1 h2)).mono box_tall).mem_closure_image (tall_closure (rail_tall h1 h2))
      exact closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact h.p_S hw) h3) (by
        have := h.miss z (rail_tall h1 h2)
        rwa [h.p_real h1 h2] at this)
  obtain ⟨Pt, hPt, he⟩ := rail_ext (Y := Y) h.rail (fun z hz => h.p_S hz) hs.diff hs.bij.injOn (fun z hz => hs.bij.mapsTo hz)
    fun z h1 h2 => by
      obtain ⟨-, r, hr, h3, Yh, h4, h5, h6, h7⟩ := hfree z h1 h2
      exact ⟨r, Yh, ⟨hr, h4, h5, h6, h7, fun z hz => hs.bij.mapsTo (h3 hz)⟩, h3⟩
  exact ⟨Pt, hPt, he, lft_ext (l := l) h.rail he (fun z hz => h.p_S hz) h.S_open hs.diff hs.lift.1 hs.lift.2 h.lft fun z h1 h2 => (hfree z h1 (Or.inl h2)).1⟩

/-- **The points of the rails are seen**, at their places. -/
theorem rail_seen {Pt : ℂ → ℂ} (hPt : Rail Pt) (he : EqOn Pt (Y ∘ p) (box N11_1FinRail.J 0 Hh)) {z : ℂ} (h1 : z.re ∈ N11_1FinRail.J)
    (h2 : z.im = 0 ∨ z.im = Hh) : (Pt z).re ∉ Bad ∧ (Pt z).re ∈ (L ∪ R)ᶜ ∧ G (Pt z).re = realPt (p z).re := by
  have hpt := rail_tall h1 h2
  have hnb := rail_nb hpt
  have e1 : Pt z = (((Pt z).re : ℝ) : ℂ) := rail_re hPt h1 h2
  have e2 := h.p_real h1 h2
  have hG : G (Pt z).re = realPt (p z).re := by
    have h3 : Tendsto Pt (𝓝[box N11_1FinRail.J 0 Hh] z) (𝓝[H] (((Pt z).re : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with w hw using hPt.up w hw⟩
      rw [← e1]; exact (hPt.cont z hpt).mono box_tall
    have h4 : Tendsto p (𝓝[box N11_1FinRail.J 0 Hh] z) (𝓝 (((p z).re : ℝ) : ℂ)) := by
      rw [← e2]; exact (h.rail.cont z hpt).mono box_tall
    refine tendsto_nhds_unique ((h.rim.land _).comp h3) (Tendsto.congr' ?_ (pt_open.continuous.continuousAt.tendsto.comp h4))
    filter_upwards [self_mem_nhdsWithin] with w hw
    show pt (p w) = pt (invFunOn Y S (Pt w))
    rw [he hw, Function.comp_apply, inv_Y h.rim (h.p_S hw)]
  have hmiss : realPt (p z).re ∉ (cutE a T).trace := by
    have := h.miss z hpt; rwa [e2] at this
  have hB : (Pt z).re ∉ Bad := fun hb => (h.rim.bad _ hb _ hG).elim (h.mark z h1 h2) hmiss
  refine ⟨hB, fun hs => ?_, hG⟩
  obtain ⟨-, h5, h6, -⟩ := h.rim.strand _ hB hs
  exact hmiss (by rw [← hG, h6]; exact (h.cut _).2 ⟨_, h5.le, rfl⟩)

/-- The heights are constant along a rail. -/
theorem heights_line {t : ℝ} (hh : t = 0 ∨ t = Hh) {z z' : ℂ} (h1 : z.re ∈ N11_1FinRail.J) (h2 : z.im = t) (h1' : z'.re ∈ N11_1FinRail.J) (h2' : z'.im = t) :
    g.w.heights k (p z).re = g.w.heights k (p z').re := by
  have hc := rail_cont h.rail hh
  have hl : IsLocallyConstant fun x : N11_1FinRail.J => g.w.heights k (p ⟨x, t⟩).re := (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
    hc.continuousAt.eventually (N42_1Fin.heights_near k g.w (h.mark ⟨x, t⟩ x.2 hh))
  have := Jconn
  have h3 := hl.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ (⟨z.re, h1⟩ : N11_1FinRail.J)) (mem_univ ⟨z'.re, h1'⟩)
  have e1 : z = ⟨z.re, t⟩ := Complex.ext rfl h2
  have e2 : z' = ⟨z'.re, t⟩ := Complex.ext rfl h2'
  rw [e1, e2]; exact h3

theorem inv_f {w : ℂ} (hw : w ∈ H) : InverseOn g.f half (pt (fc g w)) = pt w := by
  have h1 : InverseOn g.f half (pt (fc g w)) ∈ half ∧ g.f (InverseOn g.f half (pt (fc g w))) = pt (fc g w) :=
    Classical.epsilon_spec (p := fun ξ => ξ ∈ half ∧ g.f ξ = pt (fc g w)) ⟨pt w, mem_image_of_mem _ hw, (h.good.fc_pt hw).1⟩
  exact h.good.ext.1.2.2.1.injOn h1.1 (mem_image_of_mem _ hw) (h1.2.trans (h.good.fc_pt hw).1.symm)

/-- The change of the coordinate at a point which is seen. -/
theorem to_x {x : ℝ} (hx : x ∉ Bad) (hs : x ∈ (L ∪ R)ᶜ) : Tendsto Y (𝓝[S] (((value (G x)).re : ℝ) : ℂ)) (𝓝 (x : ℂ)) := by
  obtain ⟨e, -, h3, -⟩ := h.free hx hs
  set v := (value (G x)).re
  have hnb : (𝓝[H] (x : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot x
  have h4 : Tendsto (invFunOn Y S) (𝓝[H] (x : ℂ)) (𝓝[S] (v : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨lim_pt.1 (show Tendsto _ _ (𝓝 (realPt v)) from e ▸ h.rim.land x), by
    filter_upwards [self_mem_nhdsWithin] with ζ hζ using (h.inv_S hζ).1⟩
  have hcl : (v : ℂ) ∈ closure S := mem_closure_iff_nhdsWithin_neBot.2 (h4.neBot)
  obtain ⟨-, r, hr, h5, Yh, h6, -, h7, -⟩ := h.rim.side.free v hcl h3
  have h8 : Tendsto Y (𝓝[S] (v : ℂ)) (𝓝 (Yh v)) := by
    refine Tendsto.congr' ?_ ((h6.continuousOn.continuousAt (ball_mem_nhds _ hr)).tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)] with w h1 h2 using h7 ⟨h2, h.S_H h1⟩
  have h9 : Yh v = x := by
    refine tendsto_nhds_unique (h8.comp h4) (Tendsto.congr' ?_ ((continuous_id.tendsto (x : ℂ)).mono_left nhdsWithin_le_nhds))
    filter_upwards [self_mem_nhdsWithin] with ζ hζ using (h.inv_S hζ).2.symm
  rw [← h9]; exact h8

/-- **The reading of the boundary.** -/
theorem exists_rdr : ∃ A : Rdr k (lam k * (1 + B)) cL cR F E g τ, A.Q = fc g '' S := by
  obtain ⟨Pt, hPt, he, hlf⟩ := h.exists_Pt
  have hrun : ∀ {x : ℝ}, x ∉ Bad → x ∈ L ∪ R → ∃ s ∈ unitInterval, τ.run s = g.f (G x) := fun hx hs => ⟨_, h.vis.mem _, h.on_run hx hs⟩
  have htime : ∀ {x x' : ℝ}, x ∉ Bad → x' ∉ Bad → x ∈ L ∪ R → x' ∈ L ∪ R → g.f (G x) ∈ g.region → g.f (G x') ∈ g.region → θ x < θ x' →
      ∀ s ∈ unitInterval, ∀ s' ∈ unitInterval, τ.run s = g.f (G x) → τ.run s' = g.f (G x') → s < s' := fun {x x'} hx hx' hs hs' hr hr' hlt s hsI s' hsI' e e' => by
    rw [← h.time hx hs hr hsI e, ← h.time hx' hs' hr' hsI' e']
    refine lt_of_le_of_ne (h.vis.mono _ _ hlt.le) fun h5 => ?_
    have h6 : g.f (G x) = g.f (G x') := by rw [← h.on_run hx hs, ← h.on_run hx' hs', h5]
    have h7 := h.f_inj (h.G_cl x) (h.good.bd_region (h.G_cl x') hr') h6
    obtain ⟨-, a1, a2, -⟩ := h.rim.strand x hx hs
    obtain ⟨-, b1, b2, -⟩ := h.rim.strand x' hx' hs'
    exact hlt.ne (h.inj a1 b1 (pt_inj (a2.symm.trans (h7.trans b2))))
  refine ⟨{
    Q := fc g '' S, M := Y ∘ nc g, Pt := Pt, la := fun z => l (p z) + lf z, b := b, Bad := Bad, ht := ht
    Z := fun ζ => fc g (invFunOn Y S ζ), Λ := fun x => g.f (G x), v := fun x => (value (G x)).re, S := (L ∪ R)ᶜ, L := L, R := R
    gt := ⟨h.cht, fun z hz => ⟨_, h.p_S hz, (h.phys z hz).symm⟩, ?_, fun z hz => ?_, hPt⟩
    lft := hlf
    dat := h.rim.side.dat B h.cum
    mean := fun z hz => ?_
    QH := h.Q_dm.trans (h.good.dm_H)
    Zm := fun ζ hζ => ⟨mem_image_of_mem _ (h.inv_S hζ).1, ?_⟩
    Zi := fun z hz => ?_
    Zd := ?_
    gop := h.good.ext.1.2.1.1
    subg := ?_
    land := fun x => ?_
    thn := fun q x y hxy => h.not_const q hxy
    cover := fun x _ => ?_
    opL := h.rim.opL, opR := h.rim.opR
    sep := fun x hx hx' => lt_irrefl x (h.rim.sep x hx x hx')
    vm := fun x hx hs => (h.free hx hs).2.1
    v0 := fun x hx hs e => (h.free hx hs).2.2.1 (by rw [e]; simpa [realPt] using h.zero)
    vG := fun x hx hs => by rw [← (h.free hx hs).1]
    vh := fun x hx hs => (h.free hx hs).2.2.2
    vb := fun x hx hs => ?_
    vf := fun x hx hs => ?_
    vo := fun x hx x' hx' hs hs' hlt => h.rim.mono x hx x' hx' hs hs' _ _ (h.free hx hs).1 (h.free hx' hs').1 hlt
    thin := fun x y hxy hs => h.thin_run hxy hs
    ep := g.f (pt (a.η T.toNNReal))
    fib := ?_
    hL := h.rim.valL, hR := h.rim.valR
    onτ := fun x hx hs => ?_
    tL := fun x hx x' hx' hs hs' hr hr' hlt => htime hx hx' (Or.inl hs) (Or.inl hs') hr hr' (h.rim.incL x hx x' hx' hs hs' hlt)
    tR := fun x hx x' hx' hs hs' hr hr' hlt s hsI s' hsI' e e' =>
      htime hx' hx (Or.inr hs') (Or.inr hs) hr' hr (h.rim.decR x hx x' hx' hs hs' hlt) s' hsI' s hsI e' e
    sgn := fun x hx x' _ hs hs' => ⟨fun hv => h.rim.neg x hx x' hs' hs _ (h.free hx hs).1 hv, fun hv => h.rim.pos x hx x' hs' hs _ (h.free hx hs).1 hv⟩
    inner := fun x _ hs ε hε => ?_
    rail := fun z h1 h2 => ⟨(h.rail_seen hPt he h1 h2).1, (h.rail_seen hPt he h1 h2).2.1⟩
    railh := fun z z' h1 h1' h2 e => ?_ }, rfl⟩
  · exact ((h.good.fc_diff).comp h.rail.diff fun z hz => h.rail.up z hz).congr fun z hz => h.phys z hz
  · rw [he hz, h.phys z hz]; show Y (p z) = Y (nc g (fc g (p z))); rw [h.good.nc_fc (h.rail.up z hz)]
  · rw [h.mean z hz, h.rim.side.eq _ (h.p_S hz)]
    show b (Pt z) - chi k * (l (p z) + lf z) = _
    rw [he hz, Function.comp_apply]; ring
  · show Y (nc g (fc g (invFunOn Y S ζ))) = ζ
    rw [h.good.nc_fc (h.S_H (h.inv_S hζ).1), (h.inv_S hζ).2]
  · show fc g (invFunOn Y S (Y (nc g z))) = z
    rw [inv_Y h.rim (h.nc_S hz), fc_nc (h.Q_dm hz)]
  · have h2 := inv_diff h.S_open h.rim.side.diff h.rim.side.bij.injOn
    rw [show Y '' S = H from h.rim.side.bij.image_eq] at h2
    exact (h.good.fc_diff).comp h2 fun ζ hζ => h.S_H (h.inv_S hζ).1
  · rintro _ ⟨w, hw, rfl⟩
    rw [← (h.good.fc_pt (h.S_H hw)).1]; exact f_half (h.S_H hw)
  · have h1 := (h.good.ext.2 _ (h.G_cl x)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h.rim.land x, by
      filter_upwards [self_mem_nhdsWithin] with ζ hζ using subset_closure (mem_image_of_mem _ (h.S_H (h.inv_S hζ).1))⟩)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ζ hζ using (h.good.fc_pt (h.S_H (h.inv_S hζ).1)).1
  · by_cases h1 : x ∈ L
    · exact Or.inr (Or.inl h1)
    by_cases h2 : x ∈ R
    · exact Or.inr (Or.inr h2)
    · exact Or.inl fun h => h.elim h1 h2
  · have h1 := h.rim.land x
    rw [(h.free hx hs).1] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ζ hζ using (h.inv_f (h.S_H (h.inv_S hζ).1)).symm
  · have h1 : Tendsto (fun ξ : Sph => value ξ) (𝓝[half ∩ {ξ | ∃ z ∈ fc g '' S, g.f ξ = pt z}] (realPt (value (G x)).re)) (𝓝[S] (((value (G x)).re : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(N4_5.continuousAt_value (OnePoint.coe_ne_infty _)).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with ξ hξ
      obtain ⟨⟨w, hw, rfl⟩, _, ⟨w', hw', rfl⟩, e⟩ := hξ
      rw [(h.good.fc_pt hw).1] at e
      have : w = w' := h.good.fc_inj hw (h.S_H hw') (pt_inj e)
      show w ∈ S; rwa [this]
    refine ((h.to_x hx hs).comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ξ hξ
    obtain ⟨⟨w, hw, rfl⟩, -⟩ := hξ
    show Y w = Y (nc g (value (g.f (pt w))))
    rw [(h.good.fc_pt hw).1, show value (pt (fc g w)) = fc g w from rfl, h.good.nc_fc hw]
  · -- one visit of an inner point
    intro q hq hqe s hs t ht s' hs' hst hts e e'
    have key : ∀ s ∈ unitInterval, τ.run s = q → ∃ u : ℝ≥0, (u : ℝ≥0∞) < T ∧ κ u = s ∧ g.f (pt (a.η u)) = q := fun s hs e => by
      rcases h.vis.surj s hs with ⟨u, h5, h6, h7⟩ | h5
      · have hlt : (u : ℝ≥0∞) < T := lt_of_le_of_ne h5 fun e3 => hqe (by rw [← e, h6, ← e3, ENNReal.toNNReal_coe])
        exact ⟨u, hlt, h7.resolve_right fun h8 => hlt.ne h8.1, h6.symm.trans e⟩
      · exact absurd (by rw [← h5, e]; exact hq) h.f_pole
    obtain ⟨u, a1, a2, a3⟩ := key s hs e
    obtain ⟨u', b1, b2, b3⟩ := key s' hs' e'
    have h5 : a.η u = a.η u' := pt_inj (h.f_inj (h.eta_cl a1.le) (h.good.bd_region (h.eta_cl b1.le) (b3 ▸ hq)) (a3.trans b3.symm))
    have h6 : s = s' := by rw [← a2, ← b2, h.inj a1 b1 h5]
    rw [le_antisymm (hts.trans h6.ge) hst]; exact e
  · obtain ⟨s, h1, h2⟩ := hrun hx hs
    exact ⟨s, h1, h2⟩
  · have key : ∀ {U : Set ℝ}, IsOpen U → x ∈ U → (U = L ∨ U = R) → ∃ x' ∉ Bad, |x' - x| < ε ∧ x' ∈ L ∪ R ∧ g.f (G x') ∈ g.region := fun {U} hU hxU hUe => by
      obtain ⟨c, d, c1, c2, c3, c4, c5⟩ := near_iv hU hxU (show x ∈ Ioo (x - ε) (x + ε) from ⟨by linarith, by linarith⟩)
      obtain ⟨u, u1, u2, u3⟩ := h.rim.dens c d (c2.trans c3) (by rcases hUe with rfl | rfl; exacts [Or.inl c5, Or.inr c5])
      have hm : u ∈ L ∪ R := by
        have := c5 u1
        rcases hUe with rfl | rfl
        exacts [Or.inl this, Or.inr this]
      exact ⟨u, u2, abs_lt.2 ⟨by linarith [u1.1], by linarith [u1.2]⟩, hm, by rw [(h.rim.strand u u2 hm).2.2.1]; exact f_half u3⟩
    exact hs.elim (fun h1 => key h.rim.opL h1 (Or.inl rfl)) fun h1 => key h.rim.opR h1 (Or.inr rfl)
  · obtain ⟨a1, a2, a3⟩ := h.rail_seen hPt he h1 h2
    obtain ⟨b1, b2, b3⟩ := h.rail_seen hPt he h1' (e ▸ h2)
    rw [(h.free a1 a2).2.2.2, (h.free b1 b2).2.2.2, a3, b3]
    exact h.heights_line h2 h1 rfl h1' e.symm

end Base

end IGBlueprint.Lib.Wid.N11_4Sdm
