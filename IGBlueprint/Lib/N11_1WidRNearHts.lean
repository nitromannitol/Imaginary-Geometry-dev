import IGBlueprint.Lib.N11_1RepNearRai
import IGBlueprint.Lib.N11_1RepNearGat
import IGBlueprint.Lib.N11_1FinTop
import IGBlueprint.Lib.N11_1FinClose
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N42_1FinCum
import IGBlueprint.Lib.N11_1WidRNearMea

/-! # Node 11.1 for wider gates, `Near`: the heights at the rails of a gate -/

set_option autoImplicit false
noncomputable section

open Filter
open Topology
open Set
open Metric
open IGBlueprint.Lib.N11_1FinCov (box box_mono isOpen_box)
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

namespace IGBlueprint.Lib.Wid.N11_1RepNear

open IGBlueprint.Lib.N11_1RepNear

variable [Tall]

open IGBlueprint
open IGBlueprint.Lib.N11_1Rep hiding Bank Law Law.casesOn Law.half Law.mk Law.off Law.prob Law.rec
  Law.recOn Law.run Near Read Unif bankMatch bankMeans bank_quiet core_closure core_cont core_half
  core_zero f_cont f_nc inj_f off_zero tr tr_bij tr_spec trace_core trace_phys trace_zero whole wn
  wn_H
open IGBlueprint.Lib.Wid.N11_1Rep

variable {n : ℕ} {P P' : Partition n} {N : ℕ} {B δ k : ℝ}

theorem rail_tall {p : ℂ} (h1 : p.re ∈ J) (h2 : p.im = 0 ∨ p.im = Hh) : p ∈ tall :=
  ⟨h1, by rcases h2 with h | h <;> rw [h] <;> norm_num⟩

theorem rail_nb {p : ℂ} (hp : p ∈ tall) : (𝓝[box J 0 Hh] p).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 (tall_closure hp)

/-- A rail point is a real point which is no mark. -/
theorem rail_pt (h : P.valid N B δ) (i : Fin n) {p : ℂ} (h1 : p.re ∈ J) (h2 : p.im = 0 ∨ p.im = Hh) :
    ∃ s : Side, (gp P i p).re ∈ s.ray ∧ P.gate i p = realPt (gp P i p).re ∧ (gp P i p).re ∉ P.d.w.marks := by
  obtain ⟨s, x, hx, e1, e2⟩ := gate_rail h i h1 h2
  have : (gp P i p).re = x := by
    have : gp P i p = x := by show value _ = _; rw [e1]; rfl
    rw [this]; simp
  rw [this]
  exact ⟨s, hx, e1, e2⟩

/-- The heights are constant along a rail. -/
theorem heights_rail (h : P.valid N B δ) (i : Fin n) {t : ℝ} (ht : t = 0 ∨ t = Hh) {p p' : ℂ} (h1 : p.re ∈ J)
    (h2 : p.im = t) (h1' : p'.re ∈ J) (h2' : p'.im = t) :
    P.d.w.heights k (gp P i p).re = P.d.w.heights k (gp P i p').re := by
  set g : J → ℝ := fun x => (gp P i ⟨x, t⟩).re with hg
  have hgc : Continuous g := by
    refine Complex.continuous_re.comp ((gp_rail h i).cont.comp_continuous ?_ fun x => ?_)
    · have : (fun x : J => (⟨(x : ℝ), t⟩ : ℂ)) = fun x : J => ((x : ℝ) : ℂ) + t * Complex.I := by
        funext x; apply Complex.ext <;> simp
      rw [this]; fun_prop
    · exact rail_tall x.2 ht
  have hl : IsLocallyConstant fun x : J => P.d.w.heights k (g x) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    obtain ⟨s, -, -, h3⟩ := rail_pt h i (p := ⟨x, t⟩) x.2 ht
    exact hgc.continuousAt.eventually (N42_1Fin.heights_near k P.d.w h3)
  have : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  have h3 := hl.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ (⟨p.re, h1⟩ : J)) (mem_univ ⟨p'.re, h1'⟩)
  have e1 : p = ⟨p.re, t⟩ := Complex.ext rfl h2
  have e2 : p' = ⟨p'.re, t⟩ := Complex.ext rfl h2'
  rw [e1, e2]
  exact h3

/-- Equal readings give equal heights. -/
theorem same_heights (h : P.valid N B δ) (h' : P'.valid N B δ) (i : Fin n) {p : ℂ} (h1 : p.re ∈ J)
    (h2 : p.im = 0 ∨ p.im = Hh) (hs : P.d.sameReading P'.d (P.gate i p) (P'.gate i p)) :
    P.d.w.heights k (gp P i p).re = P'.d.w.heights k (gp P' i p).re := by
  obtain ⟨s, a1, a2, a3⟩ := rail_pt h i h1 h2
  obtain ⟨s', a1', a2', a3'⟩ := rail_pt h' i h1 h2
  rw [a2, a2'] at hs
  have hinj : ∀ {x y : ℝ}, realPt x = realPt y → x = y := fun e => by
    have := pt_inj (show pt _ = pt _ from e); exact_mod_cast this
  rcases hs with ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨t, x, hx, y, hy, e1, e2, e3⟩
  · exact absurd hs (OnePoint.coe_ne_infty _)
  · have h0 : (gp P i p).re = 0 := hinj (hs.trans (by simp [realPt]))
    rw [h0] at a1
    have : (0 : ℝ) < s.sign * 0 := a1
    simp at this
  · rw [hinj e1, hinj e2]
    rw [N42_1Fin.heights_cum h.1.1.1 hx (by rw [← hinj e1]; exact a3),
      N42_1Fin.heights_cum h'.1.1.1 hy (by rw [← hinj e2]; exact a3'), e3]

theorem gate_cl (h : P.valid N B δ) (i : Fin n) {z : ℂ} (hz : z ∈ tall) : P.gate i z ∈ closure half := by
  have hc : ContinuousWithinAt (P.gate i) (box J 0 Hh) z := by
    have h1 := (h.2.2.1 i).1
    rw [withRails_eq] at h1
    exact (h1 z hz).mono box_tall
  have := rail_nb hz
  refine mem_closure_of_tendsto hc.tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [gate_pt h i (box_tall hw)]
  exact mem_image_of_mem _ (gp_up h i hw)

theorem gate_cont (h : P.valid N B δ) (i : Fin n) {z : ℂ} (hz : z ∈ tall) :
    ContinuousWithinAt (P.gate i) (box J 0 Hh) z := by
  have h1 := (h.2.2.1 i).1
  rw [withRails_eq] at h1
  exact (h1 z hz).mono box_tall

theorem place_cont (h : P.valid N B δ) (i : Fin n) {z : ℂ} (hz : z ∈ tall) :
    ContinuousWithinAt (P.place i) (box J 0 Hh) z :=
  (f_cont h _ (gate_cl h i hz)).comp (gate_cont h i hz) fun _ hw => gate_cl h i (box_tall hw)

/-- At a rail point near the gates the two heights agree. -/
theorem match_heights (h : P.valid N B δ) (h' : P'.valid N B δ) (hpl : ∀ i, EqOn (P.place i) (P'.place i) withRails)
    {Z : Region} (ha : P.d.agrees P'.d Z) (i : Fin n) {p : ℂ} (h1 : p.re ∈ J)
    (h2 : p.im = 0 ∨ p.im = Hh) (hZ : P.place i p ∈ Z) :
    P.d.w.heights k (gp P i p).re = P'.d.w.heights k (gp P' i p).re := by
  have hpt := rail_tall h1 h2
  obtain ⟨s, a1, a2, a3⟩ := rail_pt h i h1 h2
  obtain ⟨v, hv, hv1, hv2, hv3⟩ := ha.2.1 (P.gate i p) ⟨gate_cl h i hpt, fun hc => by
    obtain ⟨w, hw, e⟩ := hc
    rw [a2] at e
    have e' := pt_inj (show pt w = pt _ from e)
    have h3 : (0 : ℝ) < w.im := hw
    rw [e'] at h3
    simp at h3⟩ hZ
  refine same_heights h h' i h1 h2 ?_
  have hnb := rail_nb hpt
  have h3 : Tendsto (fun z => InverseOn P'.d.f half (P.d.f (P.gate i z))) (𝓝[box J 0 Hh] p) (𝓝 v) := by
    refine hv3.comp (tendsto_nhdsWithin_iff.2 ⟨gate_cont h i hpt, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [gate_pt h i (box_tall hw)]
    exact mem_image_of_mem _ (gp_up h i hw)
  have h4 : Tendsto (P'.gate i) (𝓝[box J 0 Hh] p) (𝓝 v) := by
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have e1 : P.d.f (P.gate i w) = P'.d.f (P'.gate i w) := hpl i (withRails_eq ▸ box_tall hw)
    have e2 : P'.gate i w ∈ half := by
      rw [gate_pt h' i (box_tall hw)]; exact mem_image_of_mem _ (gp_up h' i hw)
    rw [e1]
    obtain ⟨b1, b2⟩ := f_nc h' (mem_image_of_mem P'.d.f e2)
    exact h'.1.2.1.1.2.2.1.injOn b1 e2 b2
  rwa [tendsto_nhds_unique h4 (gate_cont h' i hpt)] at hv2

end IGBlueprint.Lib.Wid.N11_1RepNear
