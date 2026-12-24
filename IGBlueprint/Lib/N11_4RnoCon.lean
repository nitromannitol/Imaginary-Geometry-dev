import IGBlueprint.Lib.N11_4RnoPth

/-! # Node 11.4, `NearOrd`: the match at the points where the two paths meet the line -/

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

theorem tr_eq (h : P.valid N B δ) (h' : P'.valid N B δ) {Z : Region} (hr : P.d.region ∩ Z = P'.d.region ∩ Z) {w : ℂ} (hw : w ∈ wn P Z) :
    tr P P' w = nc P'.d (fc P.d w) := by
  obtain ⟨a, b⟩ := fc_tr h h' hr hw
  rw [← b, nc_fc h'.1 a]

namespace Tw

variable (t : Tw P P' e e' i N B δ R)

include t

/-- **The change of the charts has a full limit** at a point where the path meets the line. -/
theorem real_lim (A : Pk k cL cR P e i m) (A' : Pk k cL cR P' e' i m') {v v' x r : ℝ} (hr : 0 < r)
    (hb : ∀ ζ ∈ ball (x : ℂ) r ∩ H, A.Zf ζ ∈ Ob P e i R) (hG : A.G x = realPt v)
    (ht : Tendsto (localCoord (InverseOn P'.d.f half ∘ P.d.f)) (𝓝[H] (v : ℂ)) (𝓝 (v' : ℂ))) :
    ∃ y : Sph, Tendsto (fun ζ => pt (A'.M (A.Zf ζ))) (𝓝[H] (x : ℂ)) (𝓝 y) := by
  have hev : ∀ᶠ ζ in 𝓝[H] (x : ℂ), ζ ∈ ball (x : ℂ) r ∩ H :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)) self_mem_nhdsWithin
  have h1 : Tendsto (fun ζ => nc P'.d (A.Zf ζ)) (𝓝[H] (x : ℂ)) (𝓝 (v' : ℂ)) := by
    refine (ht.comp (tendsto_nhdsWithin_iff.2 ⟨A.inv_lim (show A.G x = pt (v : ℂ) from hG), ?_⟩)).congr' ?_
    · filter_upwards [self_mem_nhdsWithin] with ζ hζ using A.S_H (A.inv_mem hζ).1
    · filter_upwards [hev] with ζ hζ
      have h2 := fc_pt t.v.1 (A.S_H (A.inv_mem hζ.2).1)
      refine tr_eq t.v t.v' t.ag.1 (w := invFunOn A.Y A.S ζ) ⟨A.S_H (A.inv_mem hζ.2).1, ?_⟩
      show P.d.f (pt (invFunOn A.Y A.S ζ)) ∈ interior (Zi P i R)
      rw [h2.1]; exact mem_Zi_int t.v (ne_of_H h2.2) (ob_ub (hb ζ hζ)).2
  have hfin : {y | A'.G y = pt (v' : ℂ)}.Finite := A'.rm.fin A'.fine A'.le _
  obtain ⟨y, -, hy⟩ := lim_of_finite (ψ := fun ζ => A'.M (A.Zf ζ)) hr (by
      refine ((t.duo A A').d'.continuousOn.comp ((A.Zf_cont t.v).mono inter_subset_right) fun ζ hζ => hb ζ hζ))
    ((hfin.image realPt).insert pole) fun 𝒱 h𝒱 y hy => by
      rcases A'.rm.cluster A'.S_open (g := (v' : ℂ)) (fun h => by
          have := A'.S_H h
          exact (lt_irrefl (0 : ℝ)) (by simpa using (show 0 < ((v' : ℝ) : ℂ).im from this))) 𝒱 (φ := fun ζ => nc P'.d (A.Zf ζ))
        (h𝒱 (by filter_upwards [hev] with ζ hζ using A'.nc_S t.v' (t.ob_Q' A' (hb ζ hζ)))) (h1.mono_left h𝒱) hy with h | ⟨y₀, h, h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨y₀, h', h.symm⟩
  exact ⟨y, hy⟩

/-- **The match at a point where the two paths meet the line.** Near it there are points of the paths in the half-plane. -/
theorem contact_case (A : Pk k cL cR P e i m) (A' : Pk k cL cR P' e' i m') {p : ℂ} (hl : |Real.log ‖p‖ - Real.log ‖gf P i rCenter‖| < R)
    (hp0 : p ≠ 0) {𝒰 : Ultrafilter ℂ} (h𝒰 : (𝒰 : Filter ℂ) ≤ 𝓝[Ob P e i R] p) {x y v v' : ℝ} (hx : Tendsto A.M 𝒰 (𝓝 (x : ℂ)))
    (hy : Tendsto A'.M 𝒰 (𝓝 (y : ℂ))) (h2 : y ∉ A'.Bad) (hs : x ∈ A.L ∪ A.R) (hs' : y ∈ A'.L ∪ A'.R)
    (hG : A.G x = realPt v) (hp : P.d.f (realPt v) = pt p)
    (ht : Tendsto (localCoord (InverseOn P'.d.f half ∘ P.d.f)) (𝓝[H] (v : ℂ)) (𝓝 (v' : ℂ))) :
    (x ∈ A.L ∧ y ∈ A'.L) ∨ (x ∈ A.R ∧ y ∈ A'.R) := by
  have hO : ∀ᶠ z in (𝒰 : Filter ℂ), z ∈ Ob P e i R := h𝒰 self_mem_nhdsWithin
  have hm : ∀ᶠ z in (𝒰 : Filter ℂ), z ∈ A.Q := hO.mono fun z hz => t.ob_Q A hz
  have hZl := A.Zf_lim t.v (show pt (v : ℂ) ∈ closure half from (real_cl v).1) hG hp
  obtain ⟨R₁, hR₁, hR₁'⟩ := exists_between hl
  obtain ⟨r, hr, hrb⟩ := t.half_ball A hR₁'.le hR₁ hp0 h𝒰 hx hZl
  obtain ⟨y', hy'⟩ := t.real_lim A A' hr (fun ζ hζ => (hrb ζ hζ).1) hG ht
  have k2 : Tendsto A.M 𝒰 (𝓝[H] (x : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨hx, hm.mono fun z hz => (A.Q_cht t.v).up z hz⟩
  have k3 : y' = pt (y : ℂ) := by
    refine tendsto_nhds_unique (hy'.comp k2) (Tendsto.congr' ?_ (pt_open.continuous.continuousAt.tendsto.comp hy))
    filter_upwards [hm] with z hz
    show pt (A'.M z) = pt (A'.M (A.Zf (A.M z)))
    rw [A.Zf_M t.v hz]
  subst k3
  have hy'' : Tendsto (fun ζ => A'.M (A.Zf ζ)) (𝓝[H] (x : ℂ)) (𝓝 (y : ℂ)) :=
    (N4_5.continuousAt_value (OnePoint.coe_ne_infty (y : ℂ))).tendsto.comp hy'
  -- a small interval around `y` on one side, without bad points
  obtain ⟨ε, hε, hεB, hεL, hεR⟩ : ∃ ε > 0, (∀ u : ℝ, |u - y| ≤ ε → u ∉ A'.Bad) ∧ (y ∈ A'.L → ∀ u : ℝ, |u - y| ≤ ε → u ∈ A'.L) ∧
      (y ∈ A'.R → ∀ u : ℝ, |u - y| ≤ ε → u ∈ A'.R) := by
    have key : ∀ {D : Set ℝ}, IsOpen D → ∃ ε > 0, y ∈ D → ∀ u : ℝ, |u - y| ≤ ε → u ∈ D := fun {D} hD => by
      by_cases hyD : y ∈ D
      · obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hD y hyD
        exact ⟨ρ / 2, half_pos hρ, fun _ u hu => hb (by rw [mem_ball, Real.dist_eq]; linarith)⟩
      · exact ⟨1, one_pos, fun h => absurd h hyD⟩
    obtain ⟨ε₁, a1, b1⟩ := key A'.Bad.finite_toSet.isClosed.isOpen_compl
    obtain ⟨ε₂, a2, b2⟩ := key A'.rm.opL
    obtain ⟨ε₃, a3, b3⟩ := key A'.rm.opR
    exact ⟨min ε₁ (min ε₂ ε₃), lt_min a1 (lt_min a2 a3), fun u hu => b1 h2 u (hu.trans (min_le_left _ _)),
      fun h u hu => b2 h u (hu.trans ((min_le_right _ _).trans (min_le_left _ _))),
      fun h u hu => b3 h u (hu.trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  obtain ⟨r', hr', hb'⟩ := Metric.mem_nhdsWithin_iff.1 (hy''.eventually (closedBall_mem_nhds _ hε))
  -- a point of the path in the half-plane near `x`
  obtain ⟨x₁, c1, c2, c3, c4⟩ := A.near_path hs (lt_min hr hr')
  obtain ⟨-, -, c5, -⟩ := A.rm.strand x₁ c2 (c4.elim (fun h => Or.inl h.2) fun h => Or.inr h.2)
  have hx₁ : ∀ᶠ ζ in 𝓝[H] (x₁ : ℂ), ζ ∈ ball (x : ℂ) (min r r') ∩ H := by
    refine inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ?_)) self_mem_nhdsWithin
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]; exact c1
  set g := A.a.η (A.θ x₁) with hg
  have hZ₁ : Tendsto A.Zf (𝓝[H] (x₁ : ℂ)) (𝓝 (fc P.d g)) :=
    A.Zf_lim t.v (subset_closure (mem_image_of_mem _ c3)) c5 (fc_pt t.v.1 c3).1
  have : (𝓝[H] (x₁ : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot x₁
  obtain ⟨𝒱, h𝒱⟩ := Ultrafilter.exists_le (𝓝[H] (x₁ : ℂ))
  have d1 : ∀ᶠ ζ in (𝒱 : Filter ℂ), ζ ∈ ball (x : ℂ) (min r r') ∩ H := h𝒱 hx₁
  have hg0 : fc P.d g ≠ 0 := ne_of_H (fc_pt t.v.1 c3).2
  have d2 : |Real.log ‖fc P.d g‖ - Real.log ‖gf P i rCenter‖| < R := by
    refine lt_of_le_of_lt (le_of_tendsto ((lvl_cont hg0).tendsto.comp hZ₁) ?_) hR₁'
    filter_upwards [hx₁] with ζ hζ using (hrb ζ ⟨ball_subset_ball (min_le_left _ _) hζ.1, hζ.2⟩).2.le
  obtain ⟨y₁, d3, d4⟩ : ∃ y₁ ∈ closedBall (y : ℂ) ε, Tendsto (fun ζ => A'.M (A.Zf ζ)) 𝒱 (𝓝 y₁) := by
    obtain ⟨y₁, e1, e2⟩ := (isCompact_closedBall (y : ℂ) ε).ultrafilter_le_nhds (𝒱.map fun ζ => A'.M (A.Zf ζ)) (le_principal_iff.2 (mem_map.2 (by
      filter_upwards [d1] with ζ hζ using hb' ⟨ball_subset_ball (min_le_right _ _) hζ.1, hζ.2⟩)))
    exact ⟨y₁, e1, e2⟩
  have hdm : fc P.d g ∈ dm P.d := mem_image_of_mem _ c3
  have hfr : pt (fc P.d g) ∈ Zi P i R := (mem_Zi t.v hg0).2 d2.le
  have hdm' := (t.dm_iff hfr).1 hdm
  -- the partner lies on the real line
  have hyr : y₁ = ((y₁.re : ℝ) : ℂ) := by
    have e1 : Tendsto (fun ζ => pt (A'.Y (nc P'.d (A.Zf ζ)))) 𝒱 (𝓝 (pt y₁)) := pt_open.continuous.continuousAt.tendsto.comp d4
    have e2 : Tendsto (fun ζ => nc P'.d (A.Zf ζ)) 𝒱 (𝓝 (nc P'.d (fc P.d g))) :=
      ((nc_cht t.v'.1).diff.differentiableAt ((dm_open t.v'.1).mem_nhds hdm')).continuousAt.tendsto.comp (hZ₁.mono_left h𝒱)
    have e3 : nc P'.d (fc P.d g) ∉ A'.S := fun h => by
      have h3 : pt (nc P'.d (fc P.d g)) ∈ (e'.map P'.core).trace := by
        have h4 : pt g ∈ (e.map P.core).trace := by
          rw [A.cut]
          obtain ⟨-, h5, -⟩ := A.rm.strand x₁ c2 (c4.elim (fun h => Or.inl h.2) fun h => Or.inr h.2)
          exact (N11_1Rep.pt_mem_cut A.fine A.le _).2 ⟨_, h5.le, rfl⟩
        have h7 : g ∈ wn P (Zi P i R) := ⟨c3, by
          show P.d.f (pt g) ∈ interior (Zi P i R)
          rw [(fc_pt t.v.1 c3).1]; exact mem_Zi_int t.v hg0 d2⟩
        have h5 := wd_maps t.v t.v' t.ag.1 t.he t.he' (trace_match t.ar).1 h7 h4
        rwa [tr_eq t.v t.v' t.ag.1 h7] at h5
      rw [A'.cut] at h3
      exact (A'.S_off h).2 h3
    rcases A'.rm.cluster A'.S_open e3 𝒱 (φ := fun ζ => nc P'.d (A.Zf ζ))
      (d1.mono fun ζ hζ => A'.nc_S t.v' (t.ob_Q' A' (hrb ζ ⟨ball_subset_ball (min_le_left _ _) hζ.1, hζ.2⟩).1)) e2 e1 with h | ⟨y₀, h, -⟩
    · exact absurd h (OnePoint.coe_ne_infty _)
    · rw [pt_inj (show pt _ = pt _ from h)]; simp
  have hy₁ : |y₁.re - y| ≤ ε := by
    rw [hyr, mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at d3; exact d3
  have hle : ((𝒱.map A.Zf : Ultrafilter ℂ) : Filter ℂ) ≤ 𝓝[Ob P e i R] (fc P.d g) :=
    tendsto_nhdsWithin_iff.2 ⟨hZ₁.mono_left h𝒱, d1.mono fun ζ hζ => (hrb ζ ⟨ball_subset_ball (min_le_left _ _) hζ.1, hζ.2⟩).1⟩
  have hM₁ : Tendsto A.M (𝒱.map A.Zf : Ultrafilter ℂ) (𝓝 (x₁ : ℂ)) := by
    refine Filter.tendsto_map'_iff.2 (Tendsto.congr' ?_ (show Tendsto (fun ζ : ℂ => ζ) 𝒱 (𝓝 (x₁ : ℂ)) from h𝒱.trans nhdsWithin_le_nhds))
    filter_upwards [d1] with ζ hζ using (A.M_Zf t.v hζ.2).symm
  have hM₂ : Tendsto A'.M (𝒱.map A.Zf : Ultrafilter ℂ) (𝓝 ((y₁.re : ℝ) : ℂ)) := Filter.tendsto_map'_iff.2 (hyr ▸ d4)
  have hend := t.path_case A A' d2 hg0 hdm hdm' hle hM₁ hM₂ c2 (hεB _ hy₁)
  have hdj : ∀ u, u ∈ A.L → u ∉ A.R := fun u h h' => lt_irrefl _ (A.rm.sep u h u h')
  have hdj' : ∀ u, u ∈ A'.L → u ∉ A'.R := fun u h h' => lt_irrefl _ (A'.rm.sep u h u h')
  rcases c4 with ⟨f1, f2⟩ | ⟨f1, f2⟩
  · have g1 := (hend.resolve_right fun h => hdj _ f2 h.1).2
    exact Or.inl ⟨f1, hs'.resolve_right fun h => hdj' _ g1 (hεR h _ hy₁)⟩
  · have g1 := (hend.resolve_left fun h => hdj _ h.1 f2).2
    exact Or.inr ⟨f1, hs'.resolve_left fun h => hdj' _ (hεL h _ hy₁) g1⟩

/-- **The match at every boundary point of the window**, for the points `x`, `y` of the charts which are not bad. -/
theorem all_case (A : Pk k cL cR P e i m) (A' : Pk k cL cR P' e' i m') {p : ℂ} (hl : |Real.log ‖p‖ - Real.log ‖gf P i rCenter‖| < R)
    (hp0 : p ≠ 0) {𝒰 : Ultrafilter ℂ} (h𝒰 : (𝒰 : Filter ℂ) ≤ 𝓝[Ob P e i R] p) {x y : ℝ} (hx : Tendsto A.M 𝒰 (𝓝 (x : ℂ)))
    (hy : Tendsto A'.M 𝒰 (𝓝 (y : ℂ))) (h1 : x ∉ A.Bad) (h2 : y ∉ A'.Bad) (h3 : x ≠ (A.Pt q).re) (h4 : y ≠ (A'.Pt q).re) :
    A.ht x = A'.ht y ∧ (x < (A.Pt q).re ↔ y < (A'.Pt q).re) := by
  have hZ : pt p ∈ Zi P i R := (mem_Zi t.v hp0).2 hl.le
  have hO : ∀ᶠ z in (𝒰 : Filter ℂ), z ∈ Ob P e i R := h𝒰 self_mem_nhdsWithin
  have hm : ∀ᶠ z in (𝒰 : Filter ℂ), z ∈ A.Q := hO.mono fun z hz => t.ob_Q A hz
  have hm' : ∀ᶠ z in (𝒰 : Filter ℂ), z ∈ A'.Q := hO.mono fun z hz => t.ob_Q' A' hz
  have fin : (x ∈ A.L ∧ y ∈ A'.L) ∨ (x ∈ A.R ∧ y ∈ A'.R) → A.ht x = A'.ht y ∧ (x < (A.Pt q).re ↔ y < (A'.Pt q).re) := fun h => by
    rcases h with ⟨l1, l2⟩ | ⟨l1, l2⟩
    · exact ⟨by rw [A.rm.valL x h1 l1, A'.rm.valL y h2 l2], t.ord_side A A' (Or.inl l1) (Or.inl l2)⟩
    · exact ⟨by rw [A.rm.valR x h1 l1, A'.rm.valR y h2 l2], t.ord_side A A' (Or.inr l1) (Or.inr l2)⟩
  by_cases hd : p ∈ dm P.d
  · exact fin (t.path_case A A' hl hp0 hd ((t.dm_iff hZ).1 hd) h𝒰 hx hy h1 h2)
  have hd' : p ∉ dm P'.d := fun h => hd ((t.dm_iff hZ).2 h)
  obtain ⟨v, a1, a2, a3⟩ := A.at_real t.v (h𝒰.trans nhdsWithin_le_nhds) hm hx hd h1
  obtain ⟨v', a1', a2', a3'⟩ := A'.at_real t.v' (h𝒰.trans nhdsWithin_le_nhds) hm' hy hd' h2
  have e1 : ∀ᶠ z in (𝒰 : Filter ℂ), nc P.d z ∈ H := hm.mono fun z hz => nc_mem (A.Q_dm hz)
  have e2 : ∀ᶠ z in (𝒰 : Filter ℂ), nc P'.d z ∈ H := hm'.mono fun z hz => nc_mem (A'.Q_dm hz)
  have e3 : ∀ᶠ z in (𝒰 : Filter ℂ), fc P.d (nc P.d z) = fc P'.d (nc P'.d z) := by
    filter_upwards [hm, hm'] with z hz hz'
    rw [fc_nc (A.Q_dm hz), fc_nc (A'.Q_dm hz')]
  obtain ⟨-, -, b3⟩ := free_match t.v t.v' t.ag e1 e2 e3 a2 a2' (by rw [a3]; exact hZ)
  obtain ⟨-, -, b3'⟩ := free_match t.v' t.v t.ag' e2 e1 (e3.mono fun _ h => h.symm) a2' a2 (by rw [a3']; exact hZ)
  by_cases hs : x ∈ A.L ∪ A.R
  · refine fin (t.contact_case A A' hl hp0 h𝒰 hx hy h2 hs ?_ a1 a3 b3)
    by_contra hs'
    obtain ⟨u, c1, -, c3, -⟩ := A'.rm.free y h2 (fun h => hs' (Or.inl h)) fun h => hs' (Or.inr h)
    refine c3 ?_
    rw [← realPt_inj (a1'.symm.trans c1), ← A'.cut]
    exact contact_tr t.v t.v' t.ag.1 t.he t.he' (trace_match t.ar).1 A hs a1 hp0 hl a3 b3
  · refine t.free_case A A' hZ hd hd' h𝒰 hx hy h1 h2 hs (fun hs' => ?_) h3 h4
    obtain ⟨u, c1, -, c3, -⟩ := A.rm.free x h1 (fun h => hs (Or.inl h)) fun h => hs (Or.inr h)
    refine c3 ?_
    rw [← realPt_inj (a1.symm.trans c1), ← A.cut]
    exact contact_tr t.v' t.v (t.zi ▸ t.ag.1.symm) t.he' t.he (t.zi ▸ (trace_match t.ar).2) A' hs' a1' hp0 (by rw [← t.ctr]; exact hl) a3' b3'

end Tw

end IGBlueprint.Lib.Wid.N11_4Rno
