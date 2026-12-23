import IGBlueprint.Lib.N11_3FinOrd
import IGBlueprint.Lib.N11_1WidRBank
import IGBlueprint.Lib.N11_1WidRNear
import IGBlueprint.Lib.N11_1WidCloseB
import IGBlueprint.Lib.N11_1WidArgX

/-! # Node 11.3 for wider gates: two partitions with the same gates order the accesses in the same way

`Pr` collects what a valid comparison says about its two partitions. The point zero is accessible through the common
region in both charts, so by `N11_1FinCyc.cyc` two other common accesses with equal sides are in the same order. -/

set_option autoImplicit false
noncomputable section

open Filter
open Topology
open Set
open Metric
open Function
open IGBlueprint.Lib.N11_1FinCov (box isOpen_box)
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
  Starts.word Starts.zero exists_lft gp_maps initial joint lf nearby_congr obs pushT slab slab_box
open IGBlueprint.Lib.Wid.N11_1FinDefs
open IGBlueprint.Lib.N11_1FinCyc

namespace IGBlueprint.Lib.Wid.N11_3Fin

open IGBlueprint.Lib.N11_3Fin

variable [Tall]

open IGBlueprint
open IGBlueprint.Lib.N11_1Rep hiding Bank Law Law.casesOn Law.half Law.mk Law.off Law.prob Law.rec
  Law.recOn Law.run Near Read Unif bankMatch bankMeans bank_quiet core_closure core_cont core_half
  core_zero f_cont f_nc inj_f off_zero tr tr_bij tr_spec trace_core trace_phys trace_zero whole wn
  wn_H
open IGBlueprint.Lib.Wid.N11_1Rep
open IGBlueprint.Lib.N11_1RepNear hiding Ei Qd Qd_H Qd_comp Qd_dm Qd_off Qd_open Qd_swap Wd af_row
  band_int bb beta_zb cpt_one exists_edge exists_rail fc_Wd fc_tr gate_Qd gate_miss gate_off
  gated_mono hb_box ix ix_meas lft_ext low_near mb_box measurable_vals nc_Wd offCov_lim rail_ext
  resid_lim side_on slab_J slab_cells tall_closure top_near turn_box turn_tend vals van_of
open IGBlueprint.Lib.Wid.N11_1RepNear

/-! ### The two partitions of a comparison -/

variable {n : ℕ} {P P' : Partition n} {N : ℕ} {B δ k : ℝ}

/-- What a comparison says about its two partitions at the gates. -/
structure Pr (P P' : Partition n) (N : ℕ) (B δ : ℝ) : Prop where
  v : P.valid N B δ
  v' : P'.valid N B δ
  pl : ∀ i, EqOn (P.place i) (P'.place i) withRails
  co : EqOn (P.d.f ∘ P.core) (P'.d.f ∘ P'.core) (closure half)
  rd : ∀ i, ∀ z ∈ withRails \ rect, P.d.sameReading P'.d (P.gate i z) (P'.gate i z)

theorem Pr.of {C : Comparison n} (h : C.valid N B δ) : Pr C.before C.alt N B δ :=
  ⟨h.2.2.2.1 false, h.2.2.2.1 true, h.2.2.2.2.1, h.2.2.1.1, h.2.2.2.2.2⟩

/-- The physical points in both domains. -/
def Dc (P P' : Partition n) : Set ℂ := dm P.d ∩ dm P'.d

theorem Pr.duo (h : Pr P P' N B δ) : Duo (Dc P P') (nc P.d) (nc P'.d) where
  op := (dm_open h.v.1).inter (dm_open h.v'.1)
  d := (nc_cht h.v.1).diff.mono inter_subset_left
  d' := (nc_cht h.v'.1).diff.mono inter_subset_right
  i := (nc_cht h.v.1).inj.mono inter_subset_left
  i' := (nc_cht h.v'.1).inj.mono inter_subset_right
  u z hz := (nc_cht h.v.1).up z hz.1
  u' z hz := (nc_cht h.v'.1).up z hz.2

theorem Pr.gf_dc (h : Pr P P' N B δ) (i : Fin n) {z : ℂ} (hz : z ∈ box J 0 Hh) : gf P i z ∈ Dc P P' :=
  ⟨gf_mem h.v i hz, by rw [gf_congr h.pl i hz]; exact gf_mem h.v' i hz⟩

/-- The point of the core in the plane. -/
def ce (P : Partition n) (z : ℂ) : ℂ := value (P.core (pt z))

theorem ce_mem (h : P.valid N B δ) {z : ℂ} (hz : z ∈ H) : ce P z ∈ H ∧ P.core (pt z) = pt (ce P z) := by
  obtain ⟨w, hw, e⟩ := core_half h (mem_image_of_mem pt hz)
  have : ce P z = w := by unfold ce; rw [← e]; rfl
  exact ⟨this ▸ hw, by rw [this, e]⟩

theorem Pr.ce_eq (h : Pr P P' N B δ) {z : ℂ} (hz : z ∈ H) : fc P.d (ce P z) = fc P'.d (ce P' z) := by
  have h1 := h.co (subset_closure (mem_image_of_mem pt hz))
  simp only [Function.comp_apply] at h1
  rw [(ce_mem h.v hz).2, (ce_mem h.v' hz).2, (fc_pt h.v.1 (ce_mem h.v hz).1).1,
    (fc_pt h.v'.1 (ce_mem h.v' hz).1).1] at h1
  exact pt_inj h1

theorem ce_cont (h : P.valid N B δ) : ContinuousOn (ce P) H := fun z hz => by
  have h1 : ContinuousWithinAt (fun z => P.core (pt z)) H z :=
    ((core_cont h).mono subset_closure).comp pt_open.continuous.continuousOn (mapsTo_image _ _) z hz
  refine (N4_5.continuousAt_value ?_).comp_continuousWithinAt h1
  rw [(ce_mem h hz).2]; exact OnePoint.coe_ne_infty _

/-- **Zero is an access from the center of each gate.** -/
theorem Pr.zero (h : Pr P P' N B δ) (i : Fin n) :
    ∃ γ, Acc (Dc P P') (nc P.d) (nc P'.d) (gf P i rCenter) γ 0 0 := by
  have hv : ∀ t ∈ Ico (0 : ℝ) 1, (Complex.I * (1 - t) : ℂ) ∈ H := fun t ht => by
    show 0 < (Complex.I * (1 - t) : ℂ).im
    simp; exact ht.2
  have hmem : ∀ z ∈ H, fc P.d (ce P z) ∈ Dc P P' := fun z hz =>
    ⟨mem_image_of_mem _ (ce_mem h.v hz).1, by rw [h.ce_eq hz]; exact mem_image_of_mem _ (ce_mem h.v' hz).1⟩
  have hc : ContinuousOn (fun z => fc P.d (ce P z)) H :=
    (fc_diff h.v.1).continuousOn.comp (ce_cont h.v) fun z hz => (ce_mem h.v hz).1
  have hlim : ∀ {Q : Partition n}, Q.valid N B δ → Tendsto (fun t : ℝ => ce Q (Complex.I * (1 - t))) (𝓝[<] 1)
      (𝓝 ((0 : ℝ) : ℂ)) := fun {Q} hQ => by
    have h0 : pt 0 ∈ closure half := by
      have h1 : (0 : ℂ) ∈ closure H := by
        have : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
        rw [this]; simp
      exact image_closure_subset_closure_image pt_open.continuous (mem_image_of_mem _ h1)
    have h1 : ContinuousAt value (Q.core (pt 0)) := N4_5.continuousAt_value (by
      rw [core_zero hQ]; exact OnePoint.coe_ne_infty _)
    have h2 : Tendsto (fun t : ℝ => pt (Complex.I * (1 - t))) (𝓝[<] 1) (𝓝[closure half] (pt 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : ContinuousAt (fun t : ℝ => pt (Complex.I * (1 - t))) 1 :=
          pt_open.continuous.continuousAt.comp (by fun_prop)
        have h := this.tendsto
        norm_num at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one (α := ℝ)))] with t ht ht'
        exact subset_closure (mem_image_of_mem _ (hv t ⟨le_of_lt ht', ht⟩))
    have h3 := h1.tendsto.comp ((core_cont hQ _ h0).tendsto.comp h2)
    rw [core_zero hQ, value_pt, ← Complex.ofReal_zero] at h3
    exact h3
  have hacc : Acc (Dc P P') (nc P.d) (nc P'.d) (fc P.d (ce P (Complex.I * (1 - (0 : ℝ)))))
      (fun t => fc P.d (ce P (Complex.I * (1 - t)))) 0 0 := by
    refine ⟨hc.comp (f := fun t : ℝ => (Complex.I * (1 - t) : ℂ)) (by fun_prop) hv, by simp, fun t ht => hmem _ (hv t ht), ?_, ?_⟩
    · refine (hlim h.v).congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one (α := ℝ)))] with t ht ht'
      exact (nc_fc h.v.1 (ce_mem h.v (hv t ⟨le_of_lt ht', ht⟩)).1).symm
    · refine (hlim h.v').congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one (α := ℝ)))] with t ht ht'
      have ht0 := hv t ⟨le_of_lt ht', ht⟩
      show ce P' _ = nc P'.d (fc P.d (ce P _))
      rw [h.ce_eq ht0, nc_fc h.v'.1 (ce_mem h.v' ht0).1]
  refine acc_pre ?_ hacc
  have hz0 : (⟨-1, 1 / 2⟩ : ℂ) ∈ box J 0 Hh :=
    ⟨mem_J.2 (by norm_num), one_half_pos, one_half_lt_one.trans_le one_le_Hh⟩
  obtain ⟨y, ⟨w, hw, rfl⟩, hy⟩ := (h.v.2.2.2.2.2.2 i ⟨-1, 1 / 2⟩ (rect_eq ▸ hz0)).2 (by norm_num)
  have h1 : ce P w = gp P i ⟨-1, 1 / 2⟩ := by unfold ce gp; rw [hy]
  have hp : gf P i ⟨-1, 1 / 2⟩ ∈ (fun z => fc P.d (ce P z)) '' H := ⟨w, hw, by
    simp only; rw [h1, gf_eq h.v i (box_tall hz0)]⟩
  refine JoinedIn.trans (y := gf P i ⟨-1, 1 / 2⟩) ?_ ?_
  · exact joined h.duo.op ((convex_box (convex_Ioo _ _) 0 Hh).isPreconnected.image _ (gf_diff h.v i).continuousOn)
      (by rintro _ ⟨z, hz, rfl⟩; exact h.gf_dc i hz) (mem_image_of_mem _ center_box) (mem_image_of_mem _ hz0)
  · exact joined h.duo.op ((convex_halfSpace_im_gt 0).isPreconnected.image _ hc)
      (by rintro _ ⟨z, hz, rfl⟩; exact hmem z hz) hp (mem_image_of_mem _ (hv 0 ⟨le_rfl, zero_lt_one⟩))

/-- **The points of the rails are accesses.** -/
theorem Pr.rail (h : Pr P P' N B δ) (i : Fin n) {p : ℂ} (h1 : p.re ∈ J) (h2 : p.im = 0 ∨ p.im = Hh) :
    ∃ γ, Acc (Dc P P') (nc P.d) (nc P'.d) (gf P i rCenter) γ (gp P i p).re (gp P' i p).re := by
  have hbx : ∀ t ∈ Ico (0 : ℝ) 1, rCenter + t * (p - rCenter) ∈ box J 0 Hh := fun t ht => by
    have a1 := mem_J.1 h1
    have ha : rCenter.re = 0 ∧ rCenter.im = Hh / 2 := by constructor <;> simp [rCenter]
    have hH := Hh_pos
    refine ⟨mem_J.2 ?_, ?_⟩
    · have : (rCenter + t * (p - rCenter)).re = t * p.re := by simp [ha.1]
      rw [this, abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2.le).trans_lt a1
    · have : (rCenter + t * (p - rCenter)).im = Hh / 2 + t * (p.im - Hh / 2) := by simp [ha.2]
      rw [this]
      have := ht.1; have := ht.2
      rcases h2 with h2 | h2 <;> rw [h2] <;> constructor <;> nlinarith
  have hlim : ∀ {Q : Partition n}, Q.valid N B δ → Tendsto (fun t : ℝ => gp Q i (rCenter + t * (p - rCenter))) (𝓝[<] 1)
      (𝓝 (((gp Q i p).re : ℝ) : ℂ)) := fun {Q} hQ => by
    have e : (((gp Q i p).re : ℝ) : ℂ) = gp Q i p :=
      Complex.ext (by simp) (by rw [Complex.ofReal_im, (gp_rail hQ i).real p h1 h2])
    rw [e]
    refine (((gp_rail hQ i).cont p (rail_tall h1 h2)).mono box_tall).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨seg_tend _ _, ?_⟩)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one (α := ℝ)))] with t ht ht'
    exact hbx t ⟨le_of_lt ht', ht⟩
  refine ⟨fun t => gf P i (rCenter + t * (p - rCenter)), ⟨?_, by simp, fun t ht => h.gf_dc i (hbx t ht), ?_, ?_⟩⟩
  · exact (gf_diff h.v i).continuousOn.comp (f := fun t : ℝ => rCenter + t * (p - rCenter)) (by fun_prop) hbx
  · refine (hlim h.v).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one (α := ℝ)))] with t ht ht'
    exact (nc_gf h.v i (hbx t ⟨le_of_lt ht', ht⟩)).symm
  · refine (hlim h.v').congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one (α := ℝ)))] with t ht ht'
    show _ = nc P'.d (gf P i _)
    rw [gf_congr h.pl i (hbx t ⟨le_of_lt ht', ht⟩), nc_gf h.v' i (hbx t ⟨le_of_lt ht', ht⟩)]

theorem Pr.rail_sg (h : Pr P P' N B δ) (i : Fin n) {p : ℂ} (h1 : p.re ∈ J) (h2 : p.im = 0 ∨ p.im = Hh) :
    Sg (gp P i p).re (gp P' i p).re ∧ P.d.w.heights k (gp P i p).re = P'.d.w.heights k (gp P' i p).re := by
  have hr : p ∈ withRails \ rect := ⟨withRails_eq ▸ rail_tall h1 h2, by
    rw [rect_eq]; rintro ⟨-, h3, h4⟩; rcases h2 with h | h <;> linarith⟩
  have h3 := h.rd i p hr
  refine ⟨?_, same_heights h.v h.v' i h1 h2 h3⟩
  obtain ⟨s, a1, a2, a3⟩ := rail_pt h.v i h1 h2
  obtain ⟨s', a1', a2', a3'⟩ := rail_pt h.v' i h1 h2
  rw [a2, a2'] at h3
  rcases h3 with ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨t, x, hx, y, hy, e1, e2, e3⟩
  · exact absurd hs (OnePoint.coe_ne_infty _)
  · have h0 : (gp P i p).re = 0 := realPt_inj (hs.trans (by simp [realPt]))
    rw [h0] at a1
    have : (0 : ℝ) < s.sign * 0 := a1
    simp at this
  · rw [realPt_inj e1, realPt_inj e2]; exact Sg.of_ray hx hy

end IGBlueprint.Lib.Wid.N11_3Fin
