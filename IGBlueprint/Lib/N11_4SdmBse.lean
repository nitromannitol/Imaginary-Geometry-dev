import IGBlueprint.Lib.N11_4SdmAcc
import IGBlueprint.Lib.N77_3FinFac
import IGBlueprint.Lib.N7_3FinThin

/-! # Node 11.4, seen twins: the boundary of one component, in the domain of the chord

`Base`: a chord with a path, the rim of the component of a gate, and the gate in the coordinate of the chord. `Base.not_const`: the boundary values are
constant on no interval. `Base.thin_run`: the path does not run along a part of the boundary which is seen from the component. -/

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

omit [Tall] in
/-- The map of a chord is a chart. The word of a chord after a cut at the lifetime of the stage may be at the threshold, so nothing is asked of it. -/
structure Mp (g : ChordData) : Prop where
  word : ∃ w : Word, w.ready
  ext : Extended g.f half g.region
  sub : g.region ⊆ half

namespace Mp

variable (h : Mp g)
include h

omit [Tall]

theorem good' : ∃ w : Word, (⟨w, g.f⟩ : ChordData).good := h.word.imp fun _ hw => ⟨hw, h.ext, h.sub⟩
theorem fc_pt {z : ℂ} (hz : z ∈ H) : g.f (pt z) = pt (fc g z) ∧ fc g z ∈ H := by obtain ⟨w, h1⟩ := h.good'; exact N11_1FinGeo.fc_pt (d := ⟨w, g.f⟩) h1 hz
theorem fc_diff : DifferentiableOn ℂ (fc g) H := by obtain ⟨w, h1⟩ := h.good'; exact N11_1FinGeo.fc_diff (d := ⟨w, g.f⟩) h1
theorem fc_inj : InjOn (fc g) H := by obtain ⟨w, h1⟩ := h.good'; exact N11_1FinGeo.fc_inj (d := ⟨w, g.f⟩) h1
theorem nc_fc {z : ℂ} (hz : z ∈ H) : nc g (fc g z) = z := by obtain ⟨w, h1⟩ := h.good'; exact N11_1FinGeo.nc_fc (d := ⟨w, g.f⟩) h1 hz
theorem nc_cht : Cht (dm g) (nc g) := by obtain ⟨w, h1⟩ := h.good'; exact N11_1FinGeo.nc_cht (d := ⟨w, g.f⟩) h1
theorem dm_H : dm g ⊆ H := by obtain ⟨w, h1⟩ := h.good'; exact N11_1FinGeo.dm_H (d := ⟨w, g.f⟩) h1
theorem bd_region {u : Sph} (hu : u ∈ closure half) (hf : g.f u ∈ g.region) : u ∈ half := by obtain ⟨w, h1⟩ := h.good'; exact N11_4Rno.bd_region (d := ⟨w, g.f⟩) h1 hu hf

end Mp

/-- One chord `g` with a path of the stage `a` up to the time `T`, the rim of a component `S`, and a gate `p` in the coordinate of `g`. -/
structure Base (k B cL cR : ℝ) (g : ChordData) (a : Stage) (T : ℝ≥0∞) (S : Set ℂ) (m : ℂ → ℝ) (Y : ℂ → ℂ) (b l : ℂ → ℝ) (Bad : Finset ℝ)
    (ht : ℝ → ℝ) (G : ℝ → Sph) (θ : ℝ → ℝ≥0) (L R : Set ℝ) (p : ℂ → ℂ) (lf : ℂ → ℝ) (κ : ℝ≥0 → ℝ) (τ : Curve) (F : ℂ → ℂ) (E : ℂ → ℝ) : Prop where
  good : Mp g
  rim : Rim k cL cR g.w a T S m Y b l Bad ht G θ L R
  comp : S = connectedComponentIn (off (cutE a T)) (p rCenter)
  inj : InjOn a.η {s | (s : ℝ≥0∞) < T}
  cut : ∀ z : ℂ, pt z ∈ (cutE a T).trace ↔ ∃ s : ℝ≥0, (s : ℝ≥0∞) ≤ T ∧ a.η s = z
  clo : (cutE a T).trace ⊆ closure half
  zero : pt 0 ∈ (cutE a T).trace
  fin : ∀ q : Sph, {x : ℝ | G x = q}.Finite
  thin : ∀ x y : ℝ, x < y → ∃ z ∈ Icc x y, realPt z ∉ (cutE a T).trace
  dense : ∀ s t : ℝ≥0, s < t → (t : ℝ≥0∞) ≤ T → ∃ u, s < u ∧ u < t ∧ 0 < (a.η u).im
  cum : ∀ s r, 0 ≤ r → |g.w.cum s r| ≤ B
  -- the gate
  rail : Rail p
  lft : Lft p lf
  miss : ∀ z ∈ tall, pt (p z) ∉ (cutE a T).trace
  mark : ∀ z : ℂ, z.re ∈ N11_1FinRail.J → (z.im = 0 ∨ z.im = Hh) → (p z).re ∉ g.w.marks
  phys : ∀ z ∈ box N11_1FinRail.J 0 Hh, F z = fc g (p z)
  mean : ∀ z ∈ box N11_1FinRail.J 0 Hh, E z = m (p z) - chi k * lf z
  -- the rest of the stroke
  vis : Visit τ a T g.f κ

namespace Base

variable (h : Base k B cL cR g a T S m Y b l Bad ht G θ L R p lf κ τ F E)
include h

theorem S_open : IsOpen S := h.comp ▸ (isOpen_ofc _).connectedComponentIn
theorem S_off : S ⊆ off (cutE a T) := h.comp ▸ connectedComponentIn_subset _ _
theorem S_H : S ⊆ H := h.S_off.trans (off_H _)

theorem p_S {z : ℂ} (hz : z ∈ box N11_1FinRail.J 0 Hh) : p z ∈ S := by
  have h1 : IsPreconnected (p '' box N11_1FinRail.J 0 Hh) := (convex_box (convex_Ioo _ _) 0 Hh).isPreconnected.image _ h.rail.diff.continuousOn
  rw [h.comp]
  exact h1.subset_connectedComponentIn (mem_image_of_mem _ center_box)
    (by rintro _ ⟨w, hw, rfl⟩; exact ⟨h.rail.up w hw, h.miss w (box_tall hw)⟩) (mem_image_of_mem _ hz)

theorem f_real {v : ℝ} : g.f (realPt v) ∉ g.region := fun hh => N7_3Fin.realPt_not_half v (h.good.bd_region (N7_3Fin.realPt_mem v) hh)
theorem f_pole : g.f pole ∉ g.region := fun hh => half_ne (h.good.bd_region N17_2Chart.pole_mem hh) rfl

omit [Tall] h in
theorem f_half {z : ℂ} (hz : z ∈ H) : g.f (pt z) ∈ g.region := mem_image_of_mem _ (mem_image_of_mem _ hz)

theorem f_inj {u v : Sph} (hu : u ∈ closure half) (hv : v ∈ half) (e : g.f u = g.f v) : u = v :=
  h.good.ext.1.2.2.1.injOn (h.good.bd_region hu (e ▸ mem_image_of_mem _ hv)) hv e

theorem Gc : Continuous G := land_cont h.rim.land

theorem G_cl (x : ℝ) : G x ∈ closure half := by
  have : (𝓝[H] (x : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot x
  refine mem_closure_of_tendsto (h.rim.land x) ?_
  filter_upwards [self_mem_nhdsWithin] with ζ hζ using mem_image_of_mem _ (h.S_H (invFunOn_mem (h.rim.side.bij.surjOn hζ)))

/-- The place on the line of a point which is seen. -/
theorem free {x : ℝ} (hx : x ∉ Bad) (hs : x ∈ (L ∪ R)ᶜ) : G x = realPt (value (G x)).re ∧ (value (G x)).re ∉ g.w.marks ∧
    realPt (value (G x)).re ∉ (cutE a T).trace ∧ ht x = g.w.heights k (value (G x)).re := by
  obtain ⟨v, h1, h2⟩ := h.rim.free x hx (fun h => hs (Or.inl h)) fun h => hs (Or.inr h)
  have e : (value (G x)).re = v := by rw [h1]; exact Complex.ofReal_re v
  rw [e]; exact ⟨h1, h2⟩

theorem on_run {x : ℝ} (hx : x ∉ Bad) (hs : x ∈ L ∪ R) : τ.run (κ (θ x)) = g.f (G x) := by
  obtain ⟨-, h2, h3, -⟩ := h.rim.strand x hx hs
  rw [h3]; exact h.vis.run _ h2.le

theorem cont : Continuous fun x => g.f (G x) := h.good.ext.2.comp_continuous h.Gc h.G_cl

theorem eta_cl {s : ℝ≥0} (hs : (s : ℝ≥0∞) ≤ T) : pt (a.η s) ∈ closure half := h.clo ((h.cut _).2 ⟨s, hs, rfl⟩)

/-- The time of an inner point on the rest of the stroke. -/
theorem time {x : ℝ} (hx : x ∉ Bad) (hs : x ∈ L ∪ R) (hr : g.f (G x) ∈ g.region) {s : ℝ} (hsI : s ∈ unitInterval) (e : τ.run s = g.f (G x)) : κ (θ x) = s := by
  obtain ⟨-, h2, h3, h4⟩ := h.rim.strand x hx hs
  have hGh := h.good.bd_region (h.G_cl x) hr
  rcases h.vis.surj s hsI with ⟨u, h5, h6, h7⟩ | h5
  · have e2 : a.η u = a.η (θ x) := pt_inj ((h.f_inj (h.eta_cl h5) hGh (h6.symm.trans e)).trans h3)
    have hlt : (u : ℝ≥0∞) < T := lt_of_le_of_ne h5 fun e3 => h4 (e3 ▸ ENNReal.coe_ne_top) (by rw [← e3, ENNReal.toNNReal_coe]; exact e2)
    rw [← h.inj hlt h2 e2]
    exact h7.resolve_right fun h8 => hlt.ne h8.1
  · exact absurd (by rw [← h5, e]; exact hr) h.f_pole

/-- **The boundary values are constant on no interval.** -/
theorem not_const (q : Sph) {x y : ℝ} (hxy : x < y) : ∃ z ∈ Ioo x y, g.f (G z) ≠ q := by
  by_contra hn
  push Not at hn
  obtain ⟨x', y', h1, h2, h3, h4⟩ := avoid Bad.finite_toSet hxy
  have hsub : ∀ z ∈ Ioo x' y', g.f (G z) = q := fun z hz => hn z ⟨h1.trans_lt hz.1, hz.2.trans_le h3⟩
  by_cases hs : ∀ z ∈ Ioo x' y', z ∈ (L ∪ R)ᶜ
  · obtain ⟨c, c1, c2⟩ := exists_between h2
    obtain ⟨d, d1, d2⟩ := exists_between c2
    have hc : c ∈ Ioo x' y' := ⟨c1, c2⟩
    have hd : d ∈ Ioo x' y' := ⟨c1.trans d1, d2⟩
    have hI : Icc c d ⊆ Ioo x' y' := fun z hz => ⟨c1.trans_le hz.1, hz.2.trans_lt d2⟩
    set V : ℝ → ℝ := fun z => (value (G z)).re with hV
    have hVc : ContinuousOn V (Icc c d) := fun z hz => by
      have h5 := (h.free (h4 z (hI hz)) (hs z (hI hz))).1
      have h6 : ContinuousAt value (G z) := N4_5.continuousAt_value (by rw [h5]; exact OnePoint.coe_ne_infty _)
      exact (Complex.continuous_re.continuousAt.comp (h6.comp h.Gc.continuousAt)).continuousWithinAt
    have hlt : V c < V d := h.rim.mono c (h4 c hc) d (h4 d hd) (hs c hc) (hs d hd) _ _ (h.free (h4 c hc) (hs c hc)).1 (h.free (h4 d hd) (hs d hd)).1 d1
    refine N77_3Fin.Sup.ext_const h.good.ext hlt q fun t ht => ?_
    obtain ⟨z, hz, rfl⟩ := intermediate_value_Ioo d1.le hVc ht
    have hz' := hI (Ioo_subset_Icc_self hz)
    rw [hV, ← (h.free (h4 z hz') (hs z hz')).1]; exact hsub z hz'
  · push Not at hs
    obtain ⟨z, hz, hzs⟩ := hs
    rw [notMem_compl_iff] at hzs
    have key : ∀ {U : Set ℝ}, IsOpen U → z ∈ U → (U = L ∨ U = R) → False := fun {U} hU hzU hUe => by
      obtain ⟨c, d, c1, c2, c3, c4, c5⟩ := near_iv hU hzU hz
      have hD : ∀ {c' d' : ℝ}, c ≤ c' → d' ≤ d → Ioo c' d' ⊆ L ∨ Ioo c' d' ⊆ R := fun h1 h2 => by
        have h3 := (Ioo_subset_Ioo h1 h2).trans c5
        rcases hUe with rfl | rfl
        · exact Or.inl h3
        · exact Or.inr h3
      obtain ⟨u, u1, u2, u3⟩ := h.rim.dens c z c2 (hD le_rfl c3.le)
      obtain ⟨v, v1, v2, v3⟩ := h.rim.dens z d c3 (hD c2.le le_rfl)
      have mu : u ∈ Ioo c d := ⟨u1.1, u1.2.trans c3⟩
      have mv : v ∈ Ioo c d := ⟨c2.trans v1.1, v1.2⟩
      have mem : ∀ {u : ℝ}, u ∈ Ioo c d → u ∈ L ∪ R := fun hu => by
        have := c5 hu
        rcases hUe with rfl | rfl
        · exact Or.inl this
        · exact Or.inr this
      have e1 := (h.rim.strand u u2 (mem mu)).2.2.1
      have e2 := (h.rim.strand v v2 (mem mv)).2.2.1
      have e3 : G u = G v := by
        refine h.f_inj (h.G_cl u) (by rw [e2]; exact mem_image_of_mem _ v3) ?_
        rw [hsub u ⟨c1.trans_lt mu.1, mu.2.trans_le c4⟩, hsub v ⟨c1.trans_lt mv.1, mv.2.trans_le c4⟩]
      have huv : u < v := u1.2.trans v1.1
      have e4 : θ u = θ v := h.inj (h.rim.strand u u2 (mem mu)).2.1 (h.rim.strand v v2 (mem mv)).2.1 (pt_inj (e1.symm.trans (e3.trans e2)))
      rcases hUe with rfl | rfl
      · exact (h.rim.incL u u2 v v2 (c5 mu) (c5 mv) huv).ne e4
      · exact (h.rim.decR u u2 v v2 (c5 mu) (c5 mv) huv).ne' e4
    exact hzs.elim (fun h1 => key h.rim.opL h1 (Or.inl rfl)) fun h1 => key h.rim.opR h1 (Or.inr rfl)

/-- **The rest of the stroke does not run along a part of the boundary which is seen.** -/
theorem thin_run {x y : ℝ} (hxy : x < y) (hs : ∀ z ∈ Ioo x y, z ∉ Bad → z ∈ (L ∪ R)ᶜ) : ∃ z ∈ Ioo x y, g.f (G z) ∉ τ.trace ∨
    ∃ s ∈ unitInterval, ∃ q ∈ unitInterval, ∃ s' ∈ unitInterval, s < q ∧ q < s' ∧ τ.run s = g.f (G z) ∧ τ.run s' = g.f (G z) ∧ τ.run q ≠ g.f (G z) := by
  by_contra hn
  push Not at hn
  -- an interval without exceptional points
  obtain ⟨x₁, y₁, h1, h2, h3, h4⟩ := avoid Bad.finite_toSet hxy
  obtain ⟨z₀, hz₀, hz₀'⟩ := h.not_const (g.f pole) h2
  obtain ⟨x₂, y₂, i1, i2, i3, i4, i5⟩ := near_iv ((isOpen_compl_singleton (x := g.f pole)).preimage h.cont) (x := z₀) hz₀' hz₀
  have hsub : ∀ z ∈ Ioo x₂ y₂, z ∈ Ioo x y ∧ z ∉ Bad ∧ g.f (G z) ≠ g.f pole := fun z hz => by
    have h6 : z ∈ Ioo x₁ y₁ := ⟨i1.trans_lt hz.1, hz.2.trans_le i4⟩
    exact ⟨⟨h1.trans_lt h6.1, h6.2.trans_le h3⟩, h4 z h6, i5 hz⟩
  -- a point of the path over each point
  have hex : ∀ z ∈ Ioo x₂ y₂, ∃ (r : ℝ) (s : ℝ≥0), (s : ℝ≥0∞) ≤ T ∧ a.η s = (r : ℂ) ∧ g.f (realPt r) = g.f (G z) := fun z hz => by
    obtain ⟨m1, m2, m3⟩ := hsub z hz
    obtain ⟨u, hu, hu'⟩ := (hn z m1).1
    rcases h.vis.surj u hu with ⟨s, h5, h6, -⟩ | h5
    · have h7 : g.f (pt (a.η s)) = g.f (G z) := h6.symm.trans hu'
      have h8 : pt (a.η s) ∉ half := fun h9 => by
        have := mem_image_of_mem g.f h9
        rw [h7, (h.free m2 (hs z m1 m2)).1] at this
        exact h.f_real this
      rcases N7_3Fin.closed_cases (h.eta_cl h5) with h9 | h9 | ⟨r, h9⟩
      · exact absurd h9 h8
      · exact absurd h9 (OnePoint.coe_ne_infty _)
      · exact ⟨r, s, h5, pt_inj h9, by rw [← h9]; exact h7⟩
    · exact absurd (hu'.symm.trans h5) m3
  have huq : ∀ z ∈ Ioo x₂ y₂, ∀ (r r' : ℝ), realPt r ∈ (cutE a T).trace → realPt r' ∈ (cutE a T).trace → g.f (realPt r) = g.f (G z) → g.f (realPt r') = g.f (G z) →
      r = r' := fun z hz r r' hr hr' e e' => by
    obtain ⟨m1, m2, m3⟩ := hsub z hz
    obtain ⟨s, s1, s2⟩ := (h.cut (r : ℂ)).1 hr
    obtain ⟨s', s1', s2'⟩ := (h.cut (r' : ℂ)).1 hr'
    have key : ∀ {s s' : ℝ≥0} {r r' : ℝ}, (s : ℝ≥0∞) ≤ T → (s' : ℝ≥0∞) ≤ T → a.η s = (r : ℂ) → a.η s' = (r' : ℂ) → g.f (realPt r) = g.f (G z) →
        g.f (realPt r') = g.f (G z) → ¬ s < s' := fun {s s' r r'} s1 s1' s2 s2' e e' hlt => by
      obtain ⟨q, q1, q2, q3⟩ := h.dense s s' hlt s1'
      have hq : (q : ℝ≥0∞) ≤ T := (ENNReal.coe_le_coe.2 q2.le).trans s1'
      have r1 : τ.run (κ s) = g.f (G z) := by rw [h.vis.run s s1, s2]; exact e
      have r2 : τ.run (κ s') = g.f (G z) := by rw [h.vis.run s' s1', s2']; exact e'
      have r3 : τ.run (κ q) ≠ g.f (G z) := fun h5 => by
        rw [h.vis.run q hq] at h5
        have h6 := f_half (g := g) q3
        rw [h5, (h.free m2 (hs z m1 m2)).1] at h6
        exact h.f_real h6
      refine r3 ((hn z m1).2 (κ s) (h.vis.mem s) (κ q) (h.vis.mem q) (κ s') (h.vis.mem s') ?_ ?_ r1 r2)
      · exact lt_of_le_of_ne (h.vis.mono _ _ q1.le) fun h5 => r3 (by rw [← h5]; exact r1)
      · exact lt_of_le_of_ne (h.vis.mono _ _ q2.le) fun h5 => r3 (by rw [h5]; exact r2)
    have h5 : s = s' := le_antisymm (not_lt.1 (key s1' s1 s2' s2 e' e)) (not_lt.1 (key s1 s1' s2 s2' e e'))
    have : (r : ℂ) = r' := by rw [← s2, ← s2', h5]
    exact_mod_cast this
  -- two points with different places
  obtain ⟨c, c1, c2⟩ := exists_between (i2.trans i3)
  obtain ⟨d, d1, d2⟩ := h.not_const (g.f (G c)) c2
  have hc : c ∈ Ioo x₂ y₂ := ⟨c1, c2⟩
  have hd : d ∈ Ioo x₂ y₂ := ⟨c1.trans d1.1, d1.2⟩
  have hI : Icc c d ⊆ Ioo x₂ y₂ := fun z hz => ⟨c1.trans_le hz.1, hz.2.trans_lt d1.2⟩
  obtain ⟨r, s, s1, s2, e⟩ := hex c hc
  obtain ⟨r', s', s1', s2', e'⟩ := hex d hd
  have hrt : ∀ {z : ℝ} {s : ℝ≥0}, (s : ℝ≥0∞) ≤ T → a.η s = (z : ℂ) → realPt z ∈ (cutE a T).trace := fun h1 h2 => (h.cut _).2 ⟨_, h1, h2⟩
  have hne : r ≠ r' := fun h5 => d2 (by rw [← e', ← h5, e])
  obtain ⟨z, hz, hzt⟩ : ∃ z ∈ Icc (min r r') (max r r'), realPt z ∉ (cutE a T).trace := h.thin _ _ (by rcases lt_or_gt_of_ne hne with h5 | h5 <;> simp [h5])
  -- the two closed parts
  set C : Set ℝ → Set ℝ := fun I => (fun x => g.f (G x)) ⁻¹' (g.f '' ((cutE a T).trace ∩ insert pole (realPt '' I))) with hC
  have hCc : ∀ {I : Set ℝ}, IsClosed I → IsClosed (C I) := fun {I} hI => by
    have h5 : IsClosed (insert pole (realPt '' I) : Set Sph) := by
      refine (OnePoint.isClosed_iff_of_mem (mem_insert _ _)).2 ?_
      have h6 : ((↑) : ℂ → Sph) ⁻¹' insert pole (realPt '' I) = {w : ℂ | w.im = 0} ∩ Complex.re ⁻¹' I := by
        ext w
        constructor
        · rintro (h7 | ⟨u, hu, h7⟩)
          · exact absurd h7 (OnePoint.coe_ne_infty _)
          · have h8 : (u : ℂ) = w := pt_inj h7
            rw [← h8]; exact ⟨Complex.ofReal_im u, by simpa using hu⟩
        · rintro ⟨h7, h8⟩
          exact Or.inr ⟨w.re, h8, congrArg pt (Complex.ext rfl (by simpa using h7.symm))⟩
      show IsClosed (((↑) : ℂ → Sph) ⁻¹' insert pole (realPt '' I))
      rw [h6]
      exact (isClosed_eq Complex.continuous_im continuous_const).inter (hI.preimage Complex.continuous_re)
    refine IsClosed.preimage h.cont ?_
    exact (((N9_8.isClosed_trace _).inter h5).isCompact.image_of_continuousOn (h.good.ext.2.mono (inter_subset_left.trans h.clo))).isClosed
  have hcov : Icc c d ⊆ C (Iic z) ∪ C (Ici z) := fun u hu => by
    obtain ⟨t, s, t1, t2, t3⟩ := hex u (hI hu)
    rcases le_total t z with h5 | h5
    · exact Or.inl ⟨_, ⟨hrt t1 t2, Or.inr (mem_image_of_mem _ h5)⟩, t3⟩
    · exact Or.inr ⟨_, ⟨hrt t1 t2, Or.inr (mem_image_of_mem _ h5)⟩, t3⟩
  have hcm : c ∈ Icc c d := ⟨le_rfl, d1.1.le⟩
  have hdm : d ∈ Icc c d := ⟨d1.1.le, le_rfl⟩
  have hmem : ∀ {I : Set ℝ} {u t : ℝ} {s : ℝ≥0}, (s : ℝ≥0∞) ≤ T → a.η s = (t : ℂ) → g.f (realPt t) = g.f (G u) → t ∈ I → u ∈ C I := fun h5 h6 h7 h8 =>
    ⟨_, ⟨hrt h5 h6, Or.inr (mem_image_of_mem _ h8)⟩, h7⟩
  obtain ⟨u, hu, hu1, hu2⟩ : (Icc c d ∩ (C (Iic z) ∩ C (Ici z))).Nonempty := by
    refine isPreconnected_closed_iff.1 isPreconnected_Icc _ _ (hCc isClosed_Iic) (hCc isClosed_Ici) hcov ?_ ?_
    · rcases lt_or_gt_of_ne hne with h5 | h5
      · rw [min_eq_left h5.le, max_eq_right h5.le] at hz; exact ⟨c, hcm, hmem s1 s2 e hz.1⟩
      · rw [min_eq_right h5.le, max_eq_left h5.le] at hz; exact ⟨d, hdm, hmem s1' s2' e' hz.1⟩
    · rcases lt_or_gt_of_ne hne with h5 | h5
      · rw [min_eq_left h5.le, max_eq_right h5.le] at hz; exact ⟨d, hdm, hmem s1' s2' e' hz.2⟩
      · rw [min_eq_right h5.le, max_eq_left h5.le] at hz; exact ⟨c, hcm, hmem s1 s2 e hz.2⟩
  have hu' := (hsub u (hI hu)).2.2
  have get : ∀ {I : Set ℝ}, u ∈ C I → ∃ t ∈ I, realPt t ∈ (cutE a T).trace ∧ g.f (realPt t) = g.f (G u) := fun {I} h5 => by
    obtain ⟨q, ⟨q1, q2 | ⟨t, ht, rfl⟩⟩, q3⟩ := h5
    · rw [q2] at q3; exact absurd q3.symm hu'
    · exact ⟨t, ht, q1, q3⟩
  obtain ⟨t, t1, t2, t3⟩ := get hu1
  obtain ⟨t', t1', t2', t3'⟩ := get hu2
  have h5 := huq u (hI hu) t t' t2 t2' t3 t3'
  have h6 : t = z := le_antisymm t1 (h5 ▸ t1')
  exact hzt (h6 ▸ t2)

end Base

end IGBlueprint.Lib.Wid.N11_4Sdm
