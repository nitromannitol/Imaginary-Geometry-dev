import IGBlueprint.Lib.N11_4SprOrd
import IGBlueprint.Lib.N11_1WidRUnif

/-! # Node 11.4, `PairStep`: the affinity

`mean_pair`: the difference of the two means in a gate is harmonic and vanishes at the rails. `af_pair`: so the affinity is bounded below, as in `unif`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open Filter
open Topology
open Set
open IGBlueprint.Lib.N11_1FinAff (af)
open IGBlueprint.Lib.N11_1FinCov (box box_mono cells)
open IGBlueprint.Lib.Wid.N11_1FinCov (exists_uniform)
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
  Starts.word Starts.zero exists_lft gp_maps initial joint lf nearby_congr obs pushT slab slab_box
open IGBlueprint.Lib.Wid.N11_1FinDefs
open IGBlueprint.Lib.Wid.N11_1FinDec (Van)

namespace IGBlueprint.Lib.Wid.N11_4Spr

open IGBlueprint.Lib.N11_1Rep hiding Bank Law Law.casesOn Law.half Law.mk Law.off Law.prob Law.rec Law.recOn Law.run Near Read Unif bankMatch bankMeans bank_quiet core_closure core_cont core_half core_zero f_cont f_nc inj_f off_zero tr tr_bij tr_spec trace_core trace_phys trace_zero whole wn wn_H
open IGBlueprint.Lib.Wid.N11_1Rep
open InnerProductSpace (HarmonicOnNhd)

variable [Tall]

open IGBlueprint
open IGBlueprint.Lib.N11_1RepNear hiding Ei Qd Qd_H Qd_comp Qd_dm Qd_off Qd_open Qd_swap Wd af_row
  band_int bb beta_zb cpt_one exists_edge exists_rail fc_Wd fc_tr gate_Qd gate_miss gate_off
  gated_mono hb_box ix ix_meas lft_ext low_near mb_box measurable_vals nc_Wd offCov_lim rail_ext
  resid_lim side_on slab_J slab_cells tall_closure top_near turn_box turn_tend vals van_of
open IGBlueprint.Lib.Wid.N11_1RepNear

variable {n N : ℕ} {B δ k : ℝ}

/-- The difference of the means in a gate is harmonic and vanishes at the rails. -/
theorem mean_pair {P P' : Partition n} (h : P.valid N B δ) (h' : P'.valid N B δ)
    (hrd : ∀ i, ∀ z ∈ withRails \ rect, P.d.sameReading P'.d (P.gate i z) (P'.gate i z)) {e e' : Curve} {K K' : Measure HField}
    {m m' : ℂ → ℝ} (hL : Law k P e K m) (hL' : Law k P' e' K' m') (i : Fin n) :
    HarmonicOnNhd (fun z => Ei k P m i z - Ei k P' m' i z) (box J 0 Hh) ∧
    ∀ p : ℂ, |p.re| < 7 / 2 → (p.im = 0 ∨ p.im = Hh) →
      Tendsto (fun z => Ei k P m i z - Ei k P' m' i z) (𝓝[box J 0 Hh] p) (𝓝 0) := by
  obtain ⟨τ, -, hτ⟩ := exists_top h i
  obtain ⟨τ', -, hτ'⟩ := exists_top h' i
  have g1 := gate_mean h hL i hτ
  have g2 := gate_mean h' hL' i hτ'
  have hττ := lift_top h h' i (hrd i) hτ hτ'
  have hht : ∀ p : ℂ, p.re ∈ J → (p.im = 0 ∨ p.im = Hh) → P.d.w.heights k (gp P i p).re = P'.d.w.heights k (gp P' i p).re :=
    fun p h1 h2 => by
      refine same_heights h h' i h1 h2 (hrd i p ⟨withRails_eq ▸ rail_tall h1 h2, fun hr => ?_⟩)
      have h3 : 0 < p.im ∧ p.im < Hh := hr.2
      rcases h2 with h2 | h2 <;> rw [h2] at h3
      · exact lt_irrefl _ h3.1
      · exact lt_irrefl _ h3.2
  have hJ : ∀ {p : ℂ}, |p.re| < 7 / 2 → p.re ∈ J := fun hp => mem_J.2 (hp.trans (by norm_num))
  refine ⟨fun z hz => (g1.harm z hz).sub (g2.harm z hz), fun p hp hp' => ?_⟩
  rcases hp' with h0 | h0
  · have h1 := (g1.low p (hJ hp) h0).sub (g2.low p (hJ hp) h0)
    rwa [hht p (hJ hp) (Or.inl h0), sub_self] at h1
  · have h1 := (g1.top p (hJ hp) h0).sub (g2.top p (hJ hp) h0)
    rwa [hht p (hJ hp) (Or.inr h0), hττ, sub_self] at h1

/-- **The affinity is bounded below.** `Unif` for two chords in one gate with the same readings at the rails. -/
theorem af_pair (k δ B : ℝ) (n N : ℕ) (hk : ordinary k) (hB : 0 < B) : ∃ c : ℝ, 0 < c ∧
    ∀ P P' : Partition n, P.valid N B δ → P'.valid N B δ → (∀ i, EqOn (P.place i) (P'.place i) withRails) →
      (∀ i, ∀ z ∈ withRails \ rect, P.d.sameReading P'.d (P.gate i z) (P'.gate i z)) →
      ∀ e e' K K' m m', Law k P e K m → Law k P' e' K' m' → c ≤ af (K.map (obs k P)) (K'.map (obs k P')) := by
  obtain ⟨c, hc, haf⟩ := exists_af n
  obtain ⟨τ₀, hτ₀, huni⟩ := exists_uniform n
  have hlam : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)
  have hKR := KW_pos
  have hCE : 0 < 2 * CE k B := by unfold CE; positivity
  refine ⟨Real.exp (-(τ₀ + τ₀ + c * (2 * CE k B) ^ 2) / 8), Real.exp_pos _, fun P P' h h' hpl hrd e e' K K' m m' hL hL' => ?_⟩
  have hVo : IsOpen (Qd P e ∩ Qd P' e') := (Qd_open h e).inter (Qd_open h' e')
  have hVg : ∀ {a : ℝ}, a ≤ 4 → rw' P '' box (cells n a) 0 Hh ⊆ Qd P e ∩ Qd P' e' := fun ha =>
    subset_inter (row_Qd h hL ha) (by rw [row_image hpl ha]; exact row_Qd h' hL' ha)
  have t1 : TrB P (Qd P e) (Qd P e ∩ Qd P' e') τ₀ :=
    huni (rw' P) (Qd P e) _ (row_gated h (Qd_dm e) fun i z hz => gate_Qd h hL.off i hz)
      (Qd_open h e) (Qd_H h e) hVo inter_subset_left (hVg (by norm_num))
  have t2 : TrB P (Qd P' e') (Qd P e ∩ Qd P' e') τ₀ := by
    intro r Φ hΦ hor
    rw [row_image hpl (by norm_num)] at hΦ
    exact huni (rw' P') (Qd P' e') _ (row_gated h' (Qd_dm e') fun i z hz => gate_Qd h' hL'.off i hz)
      (Qd_open h' e') (Qd_H h' e') hVo inter_subset_right (by rw [← row_image hpl (by norm_num)]; exact hVg (by norm_num))
      r Φ hΦ hor
  refine haf _ _ N B δ k e e' K K' m m' (2 * CE k B) τ₀ h h' hpl hL hL' hCE (fun i => ?_) t1 t2
  obtain ⟨g1, g2⟩ := mean_pair h h' hrd hL hL' i
  refine van_of g1 (fun z hz => ?_) g2
  obtain ⟨hzb, hzx⟩ := mb_box hz
  obtain ⟨τ, -, hτ⟩ := exists_top h i
  obtain ⟨τ', -, hτ'⟩ := exists_top h' i
  refine (abs_sub _ _).trans ?_
  linarith [(gate_mean h hL i hτ).le z hzb (hzx.le.trans (by norm_num)), (gate_mean h' hL' i hτ').le z hzb (hzx.le.trans (by norm_num))]

end IGBlueprint.Lib.Wid.N11_4Spr
