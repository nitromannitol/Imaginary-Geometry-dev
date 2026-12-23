import IGBlueprint.Lib.N11_4RnoPck
import IGBlueprint.Lib.N11_4Rdm2Defs

/-! # Node 11.4, `NearOrd`: the two sides in the window of one gate

`Tw` collects the hypotheses for one gate. `rail_all`: the rails have equal signs and heights. `ord_iff`: two accesses of the window come in
the same order. -/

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

/-! ### Signs along the rails -/

omit [Tall] in
theorem sgn_const {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {g : X → ℝ} (hg : Continuous g) (h0 : ∀ x, g x ≠ 0) (x y : X) :
    0 < g x ↔ 0 < g y := by
  have key : ∀ x y, 0 < g x → 0 < g y := fun x y h => by
    by_contra hn
    obtain ⟨z, -, hz⟩ := (isPreconnected_univ.image g hg.continuousOn).ordConnected.out (mem_image_of_mem g (mem_univ y))
      (mem_image_of_mem g (mem_univ x)) ⟨not_lt.1 hn, h.le⟩
    exact h0 z hz
  exact ⟨key x y, key y x⟩

/-- A rail as a curve. -/
theorem rail_curve (h : P.valid N B δ) (i : Fin n) {t : ℝ} (ht : t = 0 ∨ t = Hh) : Continuous fun x : N11_1FinRail.J => (gp P i ⟨x, t⟩).re := by
  refine Complex.continuous_re.comp ((gp_rail h i).cont.comp_continuous ?_ fun x => rail_tall x.2 ht)
  have : (fun x : N11_1FinRail.J => (⟨(x : ℝ), t⟩ : ℂ)) = fun x : N11_1FinRail.J => ((x : ℝ) : ℂ) + t * Complex.I := by
    funext x; apply Complex.ext <;> simp
  rw [this]; fun_prop

theorem rail_ne0 (h : P.valid N B δ) (i : Fin n) {p : ℂ} (h1 : p.re ∈ N11_1FinRail.J) (h2 : p.im = 0 ∨ p.im = Hh) : (gp P i p).re ≠ 0 := fun h0 => by
  obtain ⟨s, a1, -, -⟩ := rail_pt h i h1 h2
  rw [h0] at a1
  have : (0 : ℝ) < s.sign * 0 := a1
  simp at this

omit [Tall] in
theorem pt_eta {p : ℂ} {t : ℝ} (h : p.im = t) : (⟨p.re, t⟩ : ℂ) = p := Complex.ext rfl h.symm

omit [Tall] in
theorem Jconn : PreconnectedSpace N11_1FinRail.J := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo

/-- The sign is constant along a rail. -/
theorem sg_rail (h : P.valid N B δ) (i : Fin n) {t : ℝ} (ht : t = 0 ∨ t = Hh) {p p' : ℂ} (h1 : p.re ∈ N11_1FinRail.J) (h2 : p.im = t) (h1' : p'.re ∈ N11_1FinRail.J)
    (h2' : p'.im = t) : 0 < (gp P i p).re ↔ 0 < (gp P i p').re := by
  have := Jconn
  have key := sgn_const (rail_curve h i ht) (fun x => rail_ne0 h i (p := ⟨x, t⟩) x.2 ht) ⟨p.re, h1⟩ ⟨p'.re, h1'⟩
  simp only [pt_eta h2, pt_eta h2'] at key
  exact key

/-- Two points of different rails are different. -/
theorem rail_ne' (h : P.valid N B δ) (i : Fin n) {p r : ℂ} (h1 : p.re ∈ N11_1FinRail.J) (h2 : p.im = 0) (h1' : r.re ∈ N11_1FinRail.J) (h2' : r.im = Hh) :
    (gp P i r).re ≠ (gp P i p).re := fun e0 => by
  have h3 := (gp_rail h i).inj (rail_tall h1' (Or.inr h2')) (rail_tall h1 (Or.inl h2)) (Complex.ext e0 (by
    rw [(gp_rail h i).real p h1 (Or.inl h2), (gp_rail h i).real r h1' (Or.inr h2')]))
  rw [h3, h2] at h2'
  exact Hh_pos.ne h2'

/-- The order of the two rails is constant. -/
theorem top_rail (h : P.valid N B δ) (i : Fin n) {p p' r r' : ℂ} (h1 : p.re ∈ N11_1FinRail.J) (h2 : p.im = 0) (h1' : p'.re ∈ N11_1FinRail.J) (h2' : p'.im = 0)
    (h3 : r.re ∈ N11_1FinRail.J) (h4 : r.im = Hh) (h3' : r'.re ∈ N11_1FinRail.J) (h4' : r'.im = Hh) :
    (gp P i r).re < (gp P i p).re ↔ (gp P i r').re < (gp P i p').re := by
  have := Jconn
  have key := sgn_const (g := fun x : N11_1FinRail.J × N11_1FinRail.J => (gp P i ⟨x.1, 0⟩).re - (gp P i ⟨x.2, Hh⟩).re)
    (((rail_curve h i (Or.inl rfl)).comp continuous_fst).sub ((rail_curve h i (Or.inr rfl)).comp continuous_snd))
    (fun x => sub_ne_zero.2 (rail_ne' h i (p := ⟨x.1, 0⟩) (r := ⟨x.2, Hh⟩) x.1.2 rfl x.2.2 rfl).symm) (⟨p.re, h1⟩, ⟨r.re, h3⟩) (⟨p'.re, h1'⟩, ⟨r'.re, h3'⟩)
  simp only [pt_eta h2, pt_eta h2', pt_eta h4, pt_eta h4', sub_pos] at key
  exact key

/-- A point which is not on the lower rail is on the same side of all its points. -/
theorem low_rail (h : P.valid N B δ) (i : Fin n) {v : ℝ} (hv : ∀ p : ℂ, p.re ∈ N11_1FinRail.J → p.im = 0 → v ≠ (gp P i p).re) {p p' : ℂ} (h1 : p.re ∈ N11_1FinRail.J)
    (h2 : p.im = 0) (h1' : p'.re ∈ N11_1FinRail.J) (h2' : p'.im = 0) : v < (gp P i p).re ↔ v < (gp P i p').re := by
  have := Jconn
  have key := sgn_const (g := fun x : N11_1FinRail.J => (gp P i ⟨x, 0⟩).re - v) ((rail_curve h i (Or.inl rfl)).sub continuous_const)
    (fun x => sub_ne_zero.2 (hv ⟨x, 0⟩ x.2 rfl).symm) ⟨p.re, h1⟩ ⟨p'.re, h1'⟩
  simp only [pt_eta h2, pt_eta h2', sub_pos] at key
  exact key

/-! ### The two sides in one window -/

/-- The common hypotheses for the gate `i`. -/
structure Tw (P P' : Partition n) (e e' : Curve) (i : Fin n) (N : ℕ) (B δ R : ℝ) : Prop where
  v : P.valid N B δ
  v' : P'.valid N B δ
  pl : ∀ i, EqOn (P.place i) (P'.place i) withRails
  ag : P.d.agrees P'.d (Zi P i R)
  od : InOrder P.d P'.d (Zi P i R)
  ar : OrderedMatch (Zi P i R) (P.physical e) (P'.physical e')
  he : e.trace ⊆ closure half
  he' : e'.trace ⊆ closure half
  pos : 0 < R
  seat : ∀ t : ℝ, (t = 0 ∨ t = Hh) → ∃ p : ℂ, p.re ∈ N11_1FinRail.J ∧ p.im = t ∧ (∃ R₁ < R, P.place i p ∈ band (Real.log ‖gf P i rCenter‖) R₁) ∧
    ∃ V ⊆ box N11_1FinRail.J 0 Hh, IsPreconnected V ∧ rCenter ∈ V ∧ p ∈ closure V ∧ ∀ z ∈ V, |Real.log ‖gf P i z‖ - Real.log ‖gf P i rCenter‖| < R

/-- The component of the window which holds the center of the gate. -/
def Ob (P : Partition n) (e : Curve) (i : Fin n) (R : ℝ) : Set ℂ := connectedComponentIn (Ub P e i R) (gf P i rCenter)

theorem Ob_Q (h : P.valid N B δ) (A : Pk k cL cR P e i m) : Ob P e i R ⊆ A.Q := by
  have hs : Ob P e i R ⊆ Qd P e := (connectedComponentIn_subset _ _).trans fun z hz => hz.1
  have h1 : nc P.d '' Ob P e i R ⊆ A.S := by
    by_cases hc : gf P i rCenter ∈ Ub P e i R
    · refine (isPreconnected_connectedComponentIn.image _ ((nc_cht h.1).diff.continuousOn.mono (hs.trans (Qd_dm e)))).subset_connectedComponentIn
        ⟨_, mem_connectedComponentIn hc, nc_gf h i center_box⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [← A.cut]; exact Qd_off h (hs hz)
    · unfold Ob; rw [connectedComponentIn_eq_empty hc]; simp
  intro z hz
  exact ⟨_, h1 (mem_image_of_mem _ hz), fc_nc (Qd_dm e (hs hz))⟩

namespace Tw

variable (t : Tw P P' e e' i N B δ R)

include t

theorem ctr : gf P i rCenter = gf P' i rCenter := gf_congr t.pl i center_box

theorem ub : Ub P e i R = Ub P' e' i R := Ub_eq t.v t.v' t.pl t.ag.1 t.he t.he' t.ar

theorem ob : Ob P e i R = Ob P' e' i R := by unfold Ob; rw [t.ub, t.ctr]

theorem ub_open : IsOpen (Ub P e i R) := Ub_open t.v

theorem ob_open : IsOpen (Ob P e i R) := t.ub_open.connectedComponentIn

omit t in
theorem ob_ub : Ob P e i R ⊆ Ub P e i R := connectedComponentIn_subset _ _

variable (A : Pk k cL cR P e i m) (A' : Pk k cL cR P' e' i m')

theorem ob_Q : Ob P e i R ⊆ A.Q := Ob_Q t.v A

theorem ob_Q' : Ob P e i R ⊆ A'.Q := t.ob ▸ Ob_Q t.v' A'

theorem duo : Duo (Ob P e i R) A.M A'.M where
  op := t.ob_open
  d := (A.Q_cht t.v).diff.mono (t.ob_Q A)
  d' := (A'.Q_cht t.v').diff.mono (t.ob_Q' A')
  i := (A.Q_cht t.v).inj.mono (t.ob_Q A)
  i' := (A'.Q_cht t.v').inj.mono (t.ob_Q' A')
  u z hz := (A.Q_cht t.v).up z (t.ob_Q A hz)
  u' z hz := (A'.Q_cht t.v').up z (t.ob_Q' A' hz)

theorem ctr_mem (A : Pk k cL cR P e i m) : gf P i rCenter ∈ Ub P e i R :=
  ⟨A.Q_Qd ((A.gt t.v).maps center_box), by rw [sub_self, abs_zero]; exact t.pos⟩

/-- The reversed comparison in the window. -/
theorem ag' : P'.d.agrees P.d (Zi P i R) := ⟨t.ag.1.symm, t.ag.2.2, t.ag.2.1⟩

/-- A rail point in the window: the sign, the heights and the limit. -/
theorem rail_match {p : ℂ} (h1 : p.re ∈ N11_1FinRail.J) (h2 : p.im = 0 ∨ p.im = Hh) (hZ : P.place i p ∈ Zi P i R) :
    Sg (gp P i p).re (gp P' i p).re ∧ P.d.w.heights k (gp P i p).re = P'.d.w.heights k (gp P' i p).re ∧
      Tendsto (localCoord (InverseOn P'.d.f half ∘ P.d.f)) (𝓝[H] ((gp P i p).re : ℂ)) (𝓝 ((gp P' i p).re : ℂ)) := by
  have hpt := rail_tall h1 h2
  have := rail_nb hpt
  obtain ⟨s, a1, a2, a3⟩ := rail_pt t.v i h1 h2
  obtain ⟨s', a1', a2', a3'⟩ := rail_pt t.v' i h1 h2
  have hlim : ∀ {Q : Partition n}, Q.valid N B δ → Tendsto (gp Q i) (𝓝[box N11_1FinRail.J 0 Hh] p) (𝓝 (((gp Q i p).re : ℝ) : ℂ)) := fun {Q} hQ => by
    have e2 : gp Q i p = (((gp Q i p).re : ℝ) : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact (gp_rail hQ i).real p h1 h2)
    rw [← e2]; exact ((gp_rail hQ i).cont p hpt).mono box_tall
  obtain ⟨b1, -, b2⟩ := free_match t.v t.v' t.ag (F := 𝓝[box N11_1FinRail.J 0 Hh] p) (φ := gp P i) (φ' := gp P' i)
    (by filter_upwards [self_mem_nhdsWithin] with z hz using gp_up t.v i hz)
    (by filter_upwards [self_mem_nhdsWithin] with z hz using gp_up t.v' i hz)
    (by filter_upwards [self_mem_nhdsWithin] with z hz
        rw [← gf_eq t.v i (box_tall hz), ← gf_eq t.v' i (box_tall hz), gf_congr t.pl i hz])
    (hlim t.v) (hlim t.v') (by rw [← a2]; exact hZ)
  obtain ⟨c1, c2⟩ := heights_of (k := k) t.v t.v' a3 a3' b1
  exact ⟨c1, c2, b2⟩

/-- The seats are in the window. -/
theorem seat_Zi {p : ℂ} {R₁ : ℝ} (hR : R₁ < R) (hp : P.place i p ∈ band (Real.log ‖gf P i rCenter‖) R₁) : P.place i p ∈ Zi P i R := by
  unfold Zi; rw [level_center t.v]; exact band_le hR.le hp

/-- **All rail points**: equal signs and heights. -/
theorem rail_all {p : ℂ} (h1 : p.re ∈ N11_1FinRail.J) (h2 : p.im = 0 ∨ p.im = Hh) :
    Sg (gp P i p).re (gp P' i p).re ∧ P.d.w.heights k (gp P i p).re = P'.d.w.heights k (gp P' i p).re := by
  obtain ⟨r, b1, b2, ⟨R₁, b3, b4⟩, -⟩ := t.seat p.im h2
  obtain ⟨c1, c2, -⟩ := t.rail_match (k := k) b1 (by rw [b2]; exact h2) (t.seat_Zi b3 b4)
  refine ⟨?_, by rw [heights_rail t.v i h2 h1 rfl b1 b2, heights_rail t.v' i h2 h1 rfl b1 b2, c2]⟩
  have d1 := sg_rail t.v i h2 h1 rfl b1 b2
  have d2 := sg_rail t.v' i h2 h1 rfl b1 b2
  have d3 := rail_ne0 t.v i h1 h2
  have d4 := rail_ne0 t.v' i h1 h2
  rcases c1 with ⟨u1, u2⟩ | ⟨u1, u2⟩
  · exact Or.inl ⟨d1.2 u1, d2.2 u2⟩
  · exact Or.inr ⟨lt_of_le_of_ne (not_lt.1 fun h => absurd (d1.1 h) u1.not_gt) d3, lt_of_le_of_ne (not_lt.1 fun h => absurd (d2.1 h) u2.not_gt) d4⟩

/-- The part of the window in the coordinate of the word. -/
theorem oc_sub (A : Pk k cL cR P e i m) : IsPreconnected (nc P.d '' Ob P e i R) ∧ nc P.d '' Ob P e i R ⊆ H ∩ (P.d.f ∘ pt) ⁻¹' Zi P i R := by
  refine ⟨isPreconnected_connectedComponentIn.image _ ((nc_cht t.v.1).diff.continuousOn.mono ((t.ob_Q A).trans A.Q_dm)), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have h1 := A.Q_dm (t.ob_Q A hz)
  refine ⟨nc_mem h1, ?_⟩
  show P.d.f (pt (nc P.d z)) ∈ Zi P i R
  rw [(fc_pt t.v.1 (nc_mem h1)).1, fc_nc h1]
  exact (mem_Zi t.v (ne_of_H (dm_H t.v.1 h1))).2 (ob_ub hz).2.le

/-- **The order of two accesses of the window.** -/
theorem ord_iff (A : Pk k cL cR P e i m) {v v' u u' : ℝ} (h1 : P.d.f (realPt v) ∈ Zi P i R) (h2 : (v : ℂ) ∈ closure (nc P.d '' Ob P e i R))
    (h3 : Tendsto (localCoord (InverseOn P'.d.f half ∘ P.d.f)) (𝓝[H] (v : ℂ)) (𝓝 (v' : ℂ))) (h1' : P.d.f (realPt u) ∈ Zi P i R)
    (h2' : (u : ℂ) ∈ closure (nc P.d '' Ob P e i R))
    (h3' : Tendsto (localCoord (InverseOn P'.d.f half ∘ P.d.f)) (𝓝[H] (u : ℂ)) (𝓝 (u' : ℂ))) (hne : v ≠ u) : v < u ↔ v' < u' := by
  obtain ⟨c1, c2⟩ := t.oc_sub A
  have c3 : nc P.d '' Ob P e i R ⊆ H := c2.trans inter_subset_left
  have k1 := t.od _ c1 c2 v u v' u' h1 h1' (mem_closure_iff_nhdsWithin_neBot.1 h2) (mem_closure_iff_nhdsWithin_neBot.1 h2')
    (h3.mono_left (nhdsWithin_mono _ c3)) (h3'.mono_left (nhdsWithin_mono _ c3))
  have k2 := t.od _ c1 c2 u v u' v' h1' h1 (mem_closure_iff_nhdsWithin_neBot.1 h2') (mem_closure_iff_nhdsWithin_neBot.1 h2)
    (h3'.mono_left (nhdsWithin_mono _ c3)) (h3.mono_left (nhdsWithin_mono _ c3))
  refine ⟨k1, fun h => ?_⟩
  by_contra hn
  exact absurd (k2 (lt_of_le_of_ne (not_lt.1 hn) hne.symm)) h.not_gt

end Tw

end IGBlueprint.Lib.Wid.N11_4Rno
