import IGBlueprint.Lib.N11_1FinCapRls
import IGBlueprint.Lib.N11_1WidCapPul
import IGBlueprint.Lib.N11_1WidTop

/-! # Node 11.1 for wider gates, `CapDensity`: the two gates have matching rails (`rails`) -/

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

/-- The order of the two rails is the same for all points of the upper rail. -/
theorem top_const {P : ℂ → ℂ} (hP : Rail P) {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J)
    (h : (P (x + iH)).re < (P q).re) : (P (y + iH)).re < (P q).re := by
  by_contra hcon
  have hc : ContinuousOn (fun t : ℝ => (P (t + iH)).re) J :=
    Complex.continuous_re.comp_continuousOn (hP.cont.comp (by fun_prop) fun t ht => top_tall ht)
  obtain ⟨t, ht, e⟩ := (isPreconnected_Ioo (a := (-4 : ℝ)) (b := 4)).intermediate_value hx hy hc
    (⟨h.le, not_lt.1 hcon⟩ : (P q).re ∈ Icc _ _)
  exact rail_ne_q hP (p := t + iH) (top_tall ht).1 (Or.inr (by simp)) (fun h1 => by
    have := congrArg Complex.im h1
    simp [q] at this) e

variable {n : ℕ} {C : Comparison n} {s : Twin} {m : SphereMap} {N : ℕ} {B δ k : ℝ}

theorem good_rails (hC : C.valid N B δ) (i : Fin n) {p : ℂ} (hp : p.re ∈ J) (hr : p.im = 0 ∨ p.im = Hh) :
    (gp (C.A true) i p).re ∉ bad (C.A true).d.w ∧ (gp (C.A false) i p).re ∉ bad (C.A false).d.w ∧
      (C.A true).d.w.heights k (gp (C.A true) i p).re = (C.A false).d.w.heights k (gp (C.A false) i p).re := by
  have hv := hC.2.2.2.1
  have hpt : p ∈ tall := ⟨hp, by rcases hr with h | h <;> rw [h] <;> norm_num⟩
  have hpr : p ∈ withRails := withRails_eq ▸ hpt
  have hinj : ∀ {v v' : ℝ}, realPt v = realPt v' → v = v' := fun e => Complex.ofReal_injective (pt_inj e)
  have hg : ∀ t, (C.A t).gate i p = realPt (gp (C.A t) i p).re ∧ (gp (C.A t) i p).re ∉ (C.A t).d.w.marks :=
    fun t => by
      obtain ⟨sd, x, -, hx, hm⟩ := gate_rail (hv t) i hp hr
      have e : gp (C.A t) i p = (x : ℂ) := pt_inj (by rw [← gate_pt (hv t) i hpt, hx]; rfl)
      rw [e, Complex.ofReal_re]
      exact ⟨hx, hm⟩
  refine ⟨fun h1 => (hg true).2 (mem_bad.1 h1), fun h1 => (hg false).2 (mem_bad.1 h1), ?_⟩
  have hnr : p ∉ rect := fun h1 => by
    have := h1.2
    rcases hr with h | h <;> rw [h] at this
    · exact lt_irrefl _ this.1
    · exact lt_irrefl _ this.2
  rcases hC.2.2.2.2.2 i p ⟨hpr, hnr⟩ with h5 | h5 | ⟨sd, r, hr1, r', hr2, h5, h6, h7⟩
  · exact absurd h5.1 (gate_ne (hv false) i hpr).2.1
  · exact absurd h5.1 (gate_ne (hv false) i hpr).2.2
  · have e2 : (gp (C.A false) i p).re = r := hinj ((hg false).1.symm.trans h5)
    have e3 : (gp (C.A true) i p).re = r' := hinj ((hg true).1.symm.trans h6)
    have h1 := (hg false).2
    have h2 := (hg true).2
    rw [e2] at h1 ⊢
    rw [e3] at h2 ⊢
    rw [N42_1Fin.heights_cum (hv false).1.1.1 hr1 h1, N42_1Fin.heights_cum (hv true).1.1.1 hr2 h2]
    exact congrArg (fun c => sd.sign * lam k * (1 + c)) h7.symm

/-- **Matching rails.** -/
theorem rails (hC : C.valid N B δ) (h : s.Ok k) (hS : Starts C s m) (i : Fin n) (c : ℝ) :
    Rails (gp (C.A true) i) (gp (C.A false) i) (bad (C.A true).d.w) (bad (C.A false).d.w)
      ((C.A true).d.w.heights k) ((C.A false).d.w.heights k) c where
  good := fun p hp hr => good_rails hC i hp hr
  top := fun _ x hx => by
    have hv := hC.2.2.2.1
    have hpi := Real.pi_pos
    have h2J : (-2 : ℝ) ∈ J := by rw [mem_J]; norm_num
    have hR := fun t => gp_rail (hv t) i
    -- it is enough to look at one point on the left
    have hred : ∀ t, ((gp (C.A t) i (x + iH)).re < (gp (C.A t) i q).re ↔
        (gp (C.A t) i (((-2 : ℝ) : ℂ) + iH)).re < (gp (C.A t) i q).re) := fun t =>
      ⟨fun h1 => top_const (hR t) hx h2J h1, fun h1 => top_const (hR t) h2J hx h1⟩
    rw [hred true, hred false]
    have hpre : (((-2 : ℝ) : ℂ) + iH).re = -2 := by simp
    have hpim : (((-2 : ℝ) : ℂ) + iH).im = Hh := by simp
    obtain ⟨y, hy, hl⟩ := left_rail hC h hS i (p := ((-2 : ℝ) : ℂ) + iH) (by rw [hpre]; exact h2J)
      (by rw [hpre]; norm_num) (Or.inr hpim)
    have h3 : Tendsto (fun w => s.a true (iz C s (gf (C.A false) i w)) - s.a false (iz C s (gf (C.A false) i w)))
        (𝓝[box J 0 Hh] (((-2 : ℝ) : ℂ) + iH)) (𝓝 0) := by
      simpa using ((h.arg true y hy).comp (hl true).2).sub ((h.arg false y hy).comp (hl false).2)
    have h4 : ∀ t, Tendsto (lf (C.A t) i) (𝓝[box J 0 Hh] (((-2 : ℝ) : ℂ) + iH)) (𝓝 (if
        (gp (C.A t) i (((-2 : ℝ) : ℂ) + iH)).re < (gp (C.A t) i q).re then Real.pi else -Real.pi)) :=
      fun t => (lf_spec (hv t) i).top (hR t) q_mem h2J
    have h5 := (h4 true).sub (h4 false)
    have h6 : {v : ℂ | v.re < 0} ∈ 𝓝 (((-2 : ℝ) : ℂ) + iH) :=
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by simp)
    have h7 : Tendsto (fun w => lf (C.A true) i w - lf (C.A false) i w)
        (𝓝[box J 0 Hh] (((-2 : ℝ) : ℂ) + iH)) (𝓝 0) := by
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h6] with v hv1 hv2 using cons hC h hS i hv1 hv2
    have := (sp_lim' (top_tall h2J)).neBot
    have h8 := tendsto_nhds_unique h5 h7
    constructor <;> intro h9
    · by_contra h10
      rw [ite_eq_left h9, ite_eq_right h10] at h8
      linarith
    · by_contra h10
      rw [ite_eq_left h9, ite_eq_right h10] at h8
      linarith

end IGBlueprint.Lib.Wid.N11_1FinCap
