import IGBlueprint.Lib.N11_1FinCapBdr
import IGBlueprint.Lib.N11_1WidCapBdr

/-! # Node 11.1 for wider gates, `CapDensity`: the difference of the two means in the physical domain

`dl` is the difference of the two means on the common side and in the gates, as a function of the physical point.
It is harmonic and vanishes at the boundary (`dies`). -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open Filter
open Topology
open Set
open Function
open Metric
open InnerProductSpace
open IGBlueprint.Lib.N11_1FinCov hiding ball_cell cell_log cpt cpt_mem exists_inner exists_local
  exists_log_bound exists_unif exists_uniform slope_int volume_box_ccells wt wt_int wt_le wt_meas
  wt_nonneg
open IGBlueprint.Lib.Wid.N11_1FinCov
open IGBlueprint.Lib.N11_1FinRail hiding E E_deriv E_im E_top Gt Gt.Fd Gt.casesOn Gt.ch Gt.eq
  Gt.gated Gt.maps Gt.mk Gt.rail Gt.rec Gt.recOn Lft Lft.arg Lft.casesOn Lft.cont Lft.le Lft.low
  Lft.mk Lft.rail Lft.rec Lft.recOn Lft.top Pq_real Rail Rail.casesOn Rail.cont Rail.diff Rail.dpos
  Rail.flip Rail.inj Rail.mk Rail.mono Rail.nonneg Rail.rdiff Rail.real Rail.real0 Rail.rec
  Rail.recOn Rail.rf_neg Rail.rinj Rail.up Rails Rails.bv Rails.casesOn Rails.good Rails.mk
  Rails.rec Rails.recOn Rails.top ball_cell' ball_sub ball_wide be_lim be_rail bot_tall box_tall
  box_wide conj_low ct ct_inn deriv_turn duo_E exists_levels inn inn_box inn_convex lft_harm log_E
  lowBox low_tall mn_harm mn_rail neg_E q_box q_low rail_ne rail_ne_q real_box reg_bot reg_top
  rf_diff seg_low sp sp_acc sp_lim sp_lim' sp_mem tall top_path top_tall turn turn_box turn_diff
  turn_im turn_re turn_tall turn_turn turned_lim up_mem v2_rail
open IGBlueprint.Lib.Wid.N11_1FinRail
open IGBlueprint.Lib.N11_1FinGeo hiding center_box ct_center gate_pt gate_rail gf gf_eq gf_mem gp
  gp_up mem_nearby nc_gf place_eq rect_eq withRails_eq zn
open IGBlueprint.Lib.Wid.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinDefs hiding CapDensity Finish Row Start Starts Starts.bij Starts.bij'
  Starts.casesOn Starts.cont Starts.gen Starts.map Starts.mk Starts.rec Starts.recOn Starts.wall
  Starts.word Starts.zero exists_lft gp_maps initial joint lf obs pushT slab slab_box
open IGBlueprint.Lib.Wid.N11_1FinDefs
open IGBlueprint.Lib.N11_1FinSta (half_iff real_mem real_not pole_mem pole_not closed_cases)
open IGBlueprint.Lib.Wid.N11_1FinSta (common_sub common_rel gate_half right_not core_half wall_ne core_maps core_inj core_cont core_zero closure_common left_mem gate_ne gate_cont gate_inj wall_iff wall_same rect_sub)

namespace IGBlueprint.Lib.Wid.N11_1FinCap

open IGBlueprint.Lib.N11_1FinCap

variable [Tall]

open IGBlueprint

variable {n : ℕ} {C : Comparison n} {s : Twin} {m : SphereMap} {N : ℕ} {B δ k : ℝ}

/-- The difference of the means in the gate `i`. -/
def dg (C : Comparison n) (k : ℝ) (i : Fin n) (w : ℂ) : ℝ :=
  mn (chi k) (gp (C.A true) i) ((C.A true).d.w.mean k) (lf (C.A true) i) w -
    mn (chi k) (gp (C.A false) i) ((C.A false).d.w.mean k) (lf (C.A false) i) w

open scoped Classical in
/-- The difference of the means. -/
def dl (C : Comparison n) (s : Twin) (k : ℝ) (z : ℂ) : ℝ :=
  if z ∈ Us C s then df s k (iz C s z) else
    if hz : ∃ i : Fin n, ∃ w ∈ box J 0 Hh, gf (C.A false) i w = z then dg C k hz.choose hz.choose_spec.choose else 0

section Side

variable (hC : C.valid N B δ) (h : s.Ok k) (hS : Starts C s m)

include hC h hS

theorem dl_ph {ζ : ℂ} (hζ : ζ ∈ IGBlueprint.H) : dl C s k (Ph C s ζ) = df s k ζ := by
  rw [dl, ite_eq_left (show Ph C s ζ ∈ Us C s from mem_image_of_mem _ hζ), iz_ph hC h hS hζ]

theorem dl_gf (i : Fin n) {w : ℂ} (hw : w ∈ box J 0 Hh) : dl C s k (gf (C.A false) i w) = dg C k i w := by
  have hv := hC.2.2.2.1
  by_cases hz : gf (C.A false) i w ∈ Us C s
  · have h0 := (gf_us hC h hS i hw).1 hz
    have h1 := cons hC h hS i hw h0
    have h2 : ∀ t, s.f t (iz C s (gf (C.A false) i w)) = gp (C.A t) i w := fun t => by
      rw [f_iz hC h hS t hz, ← gf_same hC t i hw, nc_gf (hv t) i hw]
    rw [dl, ite_eq_left hz, df, mc, mc, h2, h2, hS.word, hS.word, dg, mn, mn]
    linear_combination -chi k * h1
  · have key : ∀ (j : Fin n) (v : ℂ), v ∈ box J 0 Hh → gf (C.A false) j v = gf (C.A false) i w →
        dg C k j v = dg C k i w := fun j v hv' e => by
      obtain rfl : j = i := by
        by_contra hne
        exact gp_disj (hv false) hne hv' hw e
      have h2 := congrArg (nc (C.A false).d) e
      rw [nc_gf (hv false) _ hv', nc_gf (hv false) _ hw] at h2
      rw [(gp_rail (hv false) j).inj (box_tall hv') (box_tall hw) h2]
    have he : ∃ j : Fin n, ∃ v ∈ box J 0 Hh, gf (C.A false) j v = gf (C.A false) i w := ⟨i, w, hw, rfl⟩
    rw [dl, ite_eq_right hz, dite_eq_left he]
    exact key _ _ he.choose_spec.choose_spec.1 he.choose_spec.choose_spec.2

omit h hS in
theorem dg_harm (i : Fin n) : HarmonicOnNhd (dg C k i) (box J 0 Hh) := fun z hz => by
  have hv := hC.2.2.2.1
  obtain ⟨M, d1, d0⟩ := dat (C.A true).d.w (C.A false).d.w k
  exact (mn_harm (gp_rail (hv true) i) (lf_spec (hv true) i) d1 z hz).sub
    (mn_harm (gp_rail (hv false) i) (lf_spec (hv false) i) d0 z hz)

theorem dg_rail (i : Fin n) {p : ℂ} (hp : |p.re| < 7 / 2) (hr : p.im = 0 ∨ p.im = Hh) :
    Tendsto (dg C k i) (𝓝[box J 0 Hh] p) (𝓝 0) := by
  have hv := hC.2.2.2.1
  obtain ⟨M, d1, d0⟩ := dat (C.A true).d.w (C.A false).d.w k
  exact mn_rail (gp_rail (hv true) i) (gp_rail (hv false) i) (lf_spec (hv true) i) (lf_spec (hv false) i) d1 d0
    (rails hC h hS i (chi k)) hp hr

/-- Points of the gates belong to the region. -/
theorem gf_Rg (i : Fin n) {a : ℝ} (ha : a ≤ 4) {w : ℂ} (hw : w ∈ box (Ioo (-a) a) 0 Hh) :
    gf (C.A false) i w ∈ Rg n (Us C s) (rw' (C.A false)) a := by
  have hwJ : w ∈ box J 0 Hh := box_mono (Ioo_subset_Ioo (by linarith) ha) 0 Hh hw
  have h4 : (w + ((10 * (i : ℝ) : ℝ) : ℂ)) - ((10 * (i : ℝ) : ℝ) : ℂ) ∈ box J 0 Hh := by rwa [add_sub_cancel_right]
  refine Or.inr ⟨w + ((10 * (i : ℝ) : ℝ) : ℂ), ⟨mem_cells.2 ⟨i, ?_⟩, (sh_box.1 h4).2⟩, ?_⟩
  · rw [Complex.add_re, Complex.ofReal_re, add_sub_cancel_right]
    exact abs_lt.2 hw.1
  · rw [rw'_eq _ (sh_box.1 h4).1, add_sub_cancel_right]

omit h hS in
theorem Rg_gf {a : ℝ} (ha : a ≤ 4) {z : ℂ} (hz : z ∈ rw' (C.A false) '' box (cells n a) 0 Hh) :
    ∃ i, z ∈ gf (C.A false) i '' box (Ioo (-a) a) 0 Hh := by
  obtain ⟨ξ, hξ, rfl⟩ := hz
  obtain ⟨i, hi⟩ := mem_cells.1 hξ.1
  refine ⟨i, ξ - ((10 * (i : ℝ) : ℝ) : ℂ), ⟨?_, ?_⟩, (rw'_eq _ (hi.trans_le ha)).symm⟩
  · rw [Complex.sub_re, Complex.ofReal_re]; exact abs_lt.1 hi
  · rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hξ.2

theorem dl_harm : HarmonicOnNhd (dl C s k) (Rg n (Us C s) (rw' (C.A false)) 4) := by
  have hv := hC.2.2.2.1
  rintro z (hz | hz)
  · refine (harmonicAt_congr_nhds ?_).2 (N4_1.harmonicAt_comp (df_harm h _ (iz_mem hz))
      ((iz_diff hC h hS).analyticAt ((us_open hC h hS).mem_nhds hz)))
    filter_upwards [(us_open hC h hS).mem_nhds hz] with v hv'
    rw [comp_apply, ← dl_ph hC h hS (iz_mem hv'), ph_iz hv']
  · obtain ⟨i, w, hw, rfl⟩ := Rg_gf hC le_rfl hz
    have hO := isOpen_box isOpen_J 0 Hh
    have hi : InjOn (gf (C.A false) i) (box J 0 Hh) := fun v hv1 v' hv2 e => by
      have h2 := congrArg (nc (C.A false).d) e
      rw [nc_gf (hv false) _ hv1, nc_gf (hv false) i hv2] at h2
      exact (gp_rail (hv false) i).inj (box_tall hv1) (box_tall hv2) h2
    have hop : IsOpen (gf (C.A false) i '' box J 0 Hh) :=
      QuantumZipper.CA.isOpen_image_of_injOn hO (gf_diff (hv false) i) hi hO Subset.rfl
    have hin : gf (C.A false) i w ∈ gf (C.A false) i '' box J 0 Hh := mem_image_of_mem _ hw
    refine (harmonicAt_congr_nhds ?_).2 (N4_1.harmonicAt_comp (dg_harm hC (k := k) i _ (invFunOn_mem hin))
      ((inv_diff hO (gf_diff (hv false) i) hi).analyticAt (hop.mem_nhds hin)))
    filter_upwards [hop.mem_nhds hin] with v hv'
    rw [comp_apply, ← dl_gf hC h hS i (invFunOn_mem hv'), invFunOn_eq hv']

/-- The limits in a gate. -/
theorem lim_gate (i : Fin n) (u : Ultrafilter ℂ) (hu : gf (C.A false) i '' box (Ioo (-(34 / 10)) (34 / 10)) 0 Hh ∈ u) :
    (∃ z ∈ Rg n (Us C s) (rw' (C.A false)) 4, (u : Filter ℂ) ≤ 𝓝 z) ∨ Tendsto (dl C s k) u (𝓝 0) := by
  have hv := hC.2.2.2.1
  have hsJ : box (Ioo (-(34 / 10)) (34 / 10)) 0 Hh ⊆ box J 0 Hh := box_mono (Ioo_subset_Ioo (by norm_num) (by norm_num)) 0 Hh
  set g : ℂ → ℂ := invFunOn (gf (C.A false) i) (box (Ioo (-(34 / 10)) (34 / 10)) 0 Hh) with hg
  have h1 : ∀ᶠ z in (u : Filter ℂ), g z ∈ box (Ioo (-(34 / 10)) (34 / 10)) 0 Hh ∧ gf (C.A false) i (g z) = z := by
    filter_upwards [hu] with z hz using ⟨invFunOn_mem hz, invFunOn_eq hz⟩
  set K : Set ℂ := Icc (-(34 / 10)) (34 / 10) ×ℂ Icc 0 Hh with hK
  have hKc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have h2 : K ∈ u.map g := mem_map.2 (h1.mono fun z hz =>
    Complex.mem_reProdIm.2 ⟨Ioo_subset_Icc_self hz.1.1, Ioo_subset_Icc_self hz.1.2⟩)
  obtain ⟨p, hp, hle⟩ := hKc.ultrafilter_le_nhds _ (le_principal_iff.2 h2)
  obtain ⟨hp1, hp2⟩ := Complex.mem_reProdIm.1 hp
  have hle' : Tendsto g u (𝓝[box J 0 Hh] p) := tendsto_nhdsWithin_iff.2 ⟨hle, h1.mono fun z hz => hsJ hz.1⟩
  have hpa : |p.re| < 7 / 2 := (abs_le.2 hp1).trans_lt (by norm_num)
  by_cases hr : p.im = 0 ∨ p.im = Hh
  · right
    refine ((dg_rail hC h hS i hpa hr).comp hle').congr' ?_
    filter_upwards [h1] with z hz
    rw [comp_apply, ← dl_gf hC h hS i (hsJ hz.1), hz.2]
  · left
    push Not at hr
    have hpb : p ∈ box J 0 Hh := ⟨mem_J.2 (hpa.trans (by norm_num)), lt_of_le_of_ne hp2.1 (Ne.symm hr.1),
      lt_of_le_of_ne hp2.2 hr.2⟩
    refine ⟨gf (C.A false) i p, gf_Rg hC h hS i le_rfl hpb, ?_⟩
    have h3 := ((gf_diff (hv false) i).continuousOn p hpb).tendsto.comp hle'
    exact (tendsto_id' (x := (u : Filter ℂ))).1 (h3.congr' (h1.mono fun z hz => hz.2))

/-- The limits on the common side. -/
theorem lim_side (u : Ultrafilter ℂ) (hu : Us C s ∈ u) :
    (∃ z ∈ Rg n (Us C s) (rw' (C.A false)) 4, (u : Filter ℂ) ≤ 𝓝 z) ∨ Tendsto (dl C s k) u (𝓝 0) := by
  have hv := hC.2.2.2.1
  have hH : ∀ᶠ z in (u : Filter ℂ), iz C s z ∈ IGBlueprint.H ∧ Ph C s (iz C s z) = z := by
    filter_upwards [hu] with z hz using ⟨iz_mem hz, ph_iz hz⟩
  have h1 : closure half ∈ (u.map fun z => pt (iz C s z)) :=
    mem_map.2 (hH.mono fun z hz => subset_closure (half_iff.2 hz.1))
  obtain ⟨y, hy, hle⟩ := isClosed_closure.isCompact.ultrafilter_le_nhds _ (le_principal_iff.2 h1)
  have hle : Tendsto (fun z => pt (iz C s z)) u (𝓝 y) := hle
  -- it is enough to look at the common coordinate
  have hdf : Tendsto (df s k) (map (iz C s) u) (𝓝 0) → Tendsto (dl C s k) u (𝓝 0) := fun h2 =>
    (tendsto_map'_iff.1 h2).congr' (hH.mono fun z hz => by
      rw [comp_apply, ← dl_ph hC h hS hz.1, hz.2])
  by_cases hyh : y ∈ half
  · left
    obtain ⟨ζ, hζ, rfl⟩ := hyh
    have h2 : Tendsto (iz C s) u (𝓝 ζ) := OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 hle
    refine ⟨Ph C s ζ, Or.inl (mem_image_of_mem _ hζ), ?_⟩
    have h3 := ((ph_diff hC h hS).continuousOn.continuousAt (QuantumZipper.isOpen_H.mem_nhds hζ)).tendsto.comp h2
    exact (tendsto_id' (x := (u : Filter ℂ))).1 (h3.congr' (hH.mono fun z hz => hz.2))
  by_cases hW : (C.A false).core (m y) ∈ (C.A false).wall
  · obtain ⟨i, w, hw, e⟩ := mem_iUnion.1 hW
    have hwt : w ∈ tall := withRails_eq ▸ hw.1
    -- the point of the first half-plane
    have h2 : Tendsto (fun z => s.f false (iz C s z)) u (𝓝[QuantumZipper.H] (gp (C.A false) i w)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hH.mono fun z hz => h.maps false hz.1⟩
      rw [OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff]
      have h3 : Tendsto ((C.A false).core ∘ m) (𝓝[closure half] y) (𝓝 ((C.A false).core (m y))) :=
        ((core_cont (hv false)).comp hS.cont hS.bij'.mapsTo) y hy
      have h4 := h3.comp (tendsto_nhdsWithin_iff.2 ⟨hle, hH.mono fun z hz => subset_closure (half_iff.2 hz.1)⟩)
      rw [← e, gate_pt (hv false) i hwt] at h4
      exact h4.congr' (hH.mono fun z hz => (hS.map false _ hz.1).symm)
    have h5 : ∀ᶠ z in (u : Filter ℂ), fc (C.A false).d (s.f false (iz C s z)) = z := hH.mono fun z hz => hz.2
    by_cases hr : w.im = 0 ∨ w.im = Hh
    · have h3 := h2.mono_right (rail_nhds (gp_rail (hv false) i) hwt.1 hr)
      refine lim_gate hC h hS i u ?_
      have h6 : gp (C.A false) i '' box (Ioo (-(34 / 10)) (34 / 10)) 0 Hh ∈
          map (gp (C.A false) i) (𝓝[box J 0 Hh] w) := by
        refine image_mem_map ?_
        have h7 : {v : ℂ | |v.re| < 34 / 10} ∈ 𝓝 w :=
          (isOpen_lt Complex.continuous_re.abs continuous_const).mem_nhds (by
            show |w.re| < _
            rw [hw.2]; norm_num)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h7] with v hv1 hv2 using ⟨abs_lt.1 hv2, hv1.2⟩
      filter_upwards [h3 h6, h5] with z hz1 hz2
      obtain ⟨v, hv1, hv2⟩ := hz1
      refine ⟨v, hv1, ?_⟩
      rw [gf_eq (hv false) i (box_tall (box_mono (Ioo_subset_Ioo (by norm_num) (by norm_num)) 0 Hh hv1)), hv2, hz2]
    · left
      push Not at hr
      have hwb : w ∈ box J 0 Hh := ⟨hwt.1, lt_of_le_of_ne hwt.2.1 (Ne.symm hr.1), lt_of_le_of_ne hwt.2.2 hr.2⟩
      refine ⟨gf (C.A false) i w, gf_Rg hC h hS i le_rfl hwb, ?_⟩
      have h3 := (((fc_diff (hv false).1).continuousOn _ (gp_up (hv false) i hwb)).tendsto.comp h2).congr' h5
      rw [← gf_eq (hv false) i hwt] at h3
      exact (tendsto_id' (x := (u : Filter ℂ))).1 h3
  · right
    refine hdf ?_
    have hlH : map (iz C s) (u : Filter ℂ) ≤ 𝓟 IGBlueprint.H :=
      le_principal_iff.2 (mem_map.2 (hH.mono fun z hz => hz.1))
    rcases hS.gen false y ⟨hy, hyh⟩ hW with ⟨x, hx, rfl⟩ | ⟨rfl, hp⟩
    · have h2 : Tendsto (iz C s) u (𝓝 (x : ℂ)) := OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 hle
      exact (df_real h hx).mono_left (le_inf h2 hlH)
    · refine df_pole hC h hS hp hlH ?_
      rw [tendsto_norm_atTop_iff_cobounded, Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact,
        ← OnePoint.comap_coe_nhds_infty, tendsto_comap_iff]
      exact tendsto_map'_iff.2 hle

/-- **The difference of the means is harmonic and vanishes at the boundary.** -/
theorem dies : Dies n (Us C s) (rw' (C.A false)) (dl C s k) where
  harm := dl_harm hC h hS
  lim := fun u hu => by
    rcases (Ultrafilter.union_mem_iff.1 hu) with h1 | h1
    · exact lim_side hC h hS u h1
    · have h2 : (⋃ i ∈ (univ : Set (Fin n)), gf (C.A false) i '' box (Ioo (-(34 / 10)) (34 / 10)) 0 Hh) ∈ u :=
        mem_of_superset h1 fun z hz => by simpa using Rg_gf hC (by norm_num) hz
      obtain ⟨i, -, hi⟩ := (Ultrafilter.finite_biUnion_mem_iff finite_univ).1 h2
      exact lim_gate hC h hS i u hi

end Side

end IGBlueprint.Lib.Wid.N11_1FinCap
