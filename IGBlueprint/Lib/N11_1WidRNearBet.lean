import IGBlueprint.Lib.N11_1RepNearBet
import IGBlueprint.Lib.N11_1WidRNearPhy

/-! # Node 11.1 for wider gates, `Near`: the hypotheses of the decay for the difference of the means -/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open Filter
open Topology
open Set
open Metric
open InnerProductSpace
open scoped NNReal ENNReal
open QuantumZipper.CA.Koebe (koebeDistExp koebeDistExp_pos)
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

namespace IGBlueprint.Lib.Wid.N11_1RepNear

open IGBlueprint.Lib.N11_1RepNear

variable [Tall]

open IGBlueprint
open IGBlueprint.Lib.N11_1Rep hiding Bank Law Law.casesOn Law.half Law.mk Law.off Law.prob Law.rec
  Law.recOn Law.run Near Read Unif bankMatch bankMeans bank_quiet core_closure core_cont core_half
  core_zero f_cont f_nc inj_f off_zero tr tr_bij tr_spec trace_core trace_phys trace_zero whole wn
  wn_H
open IGBlueprint.Lib.Wid.N11_1Rep

variable {n : ℕ} {P P' : Partition n} {N : ℕ} {B δ k R : ℝ} {e e' : Curve} {K K' : Measure HField} {m m' : ℂ → ℝ}

/-- The data of one mean on a connected part of the physical domain. -/
theorem side_on (h : P.valid N B δ) (hL : Law k P e K m) {U : Set ℂ} (hU : IsPreconnected U) {z : ℂ} (hz : z ∈ U)
    (hUQ : U ⊆ Qd P e) : ∃ (O : Set ℂ) (Y : ℂ → ℂ) (b l : ℂ → ℝ), IsOpen O ∧ MapsTo (nc P.d) U O ∧ O ⊆ H ∧
      DifferentiableOn ℂ Y O ∧ InjOn Y O ∧ Lift O Y l ∧ (∀ w ∈ O, m w = b (Y w) - chi k * l w) ∧
      ∀ w ∈ O, |b (Y w)| ≤ lam k * (1 + B) := by
  obtain ⟨st, T, -, -, hc, hm, -⟩ := hL.run
  have hoff : ∀ w ∈ U, nc P.d w ∈ off (e.map P.core) := fun w hw => Qd_off h (hUQ hw)
  have hS := isOpen_ofc (e.map P.core)
  rw [hc] at hoff hS
  obtain ⟨Y, b, l, Bad, g, hs⟩ := hm.side _ (hoff z hz)
  refine ⟨_, Y, b, l, hS.connectedComponentIn, ?_, (connectedComponentIn_subset _ _).trans (off_H _), hs.diff,
    hs.bij.injOn, hs.lift, hs.eq, fun w hw => (hs.dat B fun s r hr => (h.2.1 s).2 r hr).le _ (hs.bij.mapsTo hw)⟩
  have hnd : ContinuousOn (nc P.d) U :=
    (inv_diff QuantumZipper.isOpen_H (fc_diff h.1) (fc_inj h.1)).continuousOn.mono (hUQ.trans (Qd_dm e))
  intro w hw
  exact (hU.image _ hnd).subset_connectedComponentIn (mem_image_of_mem _ hz)
    (by rintro _ ⟨v, hv, rfl⟩; exact hoff v hv) (mem_image_of_mem _ hw)

variable (k m m') in

/-- The difference of the means in the half-plane. -/
def bb (P P' : Partition n) (a : ℂ → ℝ) (z : ℂ) : ℝ := m z - m' (tr P P' z) + chi k * a z

/-- **The difference of the means satisfies the hypotheses of the decay.** -/
theorem beta_zb (h : P.valid N B δ) (h' : P'.valid N B δ)
    (hr : P.d.region ∩ P.nearby R = P'.d.region ∩ P.nearby R)
    (hL : Law k P e K m) (hL' : Law k P' e' K' m')
    (hb : BijOn (tr P P') (Wd P (P.nearby R) e) (Wd P' (P.nearby R) e')) {a : ℂ → ℝ}
    (ha : Lift (wn P (P.nearby R)) (tr P P') a) (hbh : Harmonic (Wd P (P.nearby R) e) (bb k m m' P P' a))
    (hb0 : ∀ u ∈ closure (pt '' Wd P (P.nearby R) e) \ pt '' Wd P (P.nearby R) e, P.d.f u ∈ interior (P.nearby R) →
      Tendsto (bb k m m' P P' a) (comap pt (𝓝 u) ⊓ 𝓟 (Wd P (P.nearby R) e)) (𝓝 0)) (i : Fin n) :
    Zb (Qd P e) (bb k m m' P P' a ∘ nc P.d) (Real.log ‖gf P i rCenter‖) R (CO k B) := by
  set l := Real.log ‖gf P i rCenter‖ with hl
  set Z := P.nearby R with hZ
  have hne : ∀ z ∈ Qd P e, z ≠ 0 := fun z hz h0 => by
    have h1 : (0 : ℝ) < z.im := Qd_H h e hz
    rw [h0] at h1; exact lt_irrefl _ h1
  have hint : ∀ z ∈ Qd P e, |lv l z| < R → pt z ∈ interior Z := fun z hz hlz => band_int h i (hne z hz) hlz
  have hWd : ∀ z ∈ Qd P e, |lv l z| < R → nc P.d z ∈ Wd P Z e := fun z hz hlz => nc_Wd h hz (hint z hz hlz)
  have hncd : DifferentiableOn ℂ (nc P.d) (dm P.d) := inv_diff QuantumZipper.isOpen_H (fc_diff h.1) (fc_inj h.1)
  have hncd' : DifferentiableOn ℂ (nc P'.d) (dm P'.d) :=
    inv_diff QuantumZipper.isOpen_H (fc_diff h'.1) (fc_inj h'.1)
  have hswap := fun z (hz : z ∈ Qd P e) (hlz : |lv l z| < R) => (Qd_swap h h' hr hb (hint z hz hlz)).1 hz
  have hlvc : ∀ w : ℂ, w ≠ 0 → ContinuousAt (fun w : ℂ => |lv l w|) w := fun w hw =>
    (((Real.continuousAt_log (norm_ne_zero_iff.2 hw)).comp continuous_norm.continuousAt).sub continuousAt_const).abs
  refine ⟨Qd_open h e, Qd_H h e, fun z hz => Qd_comp h hL hz, fun z hz hlz => ?_, fun p hp hp0 hlp => ?_,
    fun z ρ hball w hw hρ => ?_⟩
  · exact N4_1.harmonicAt_comp (hbh _ (hWd z hz hlz))
      (hncd.analyticAt ((dm_open h.1).mem_nhds (Qd_dm e hz)))
  · -- the boundary values
    refine tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝒰 h𝒰 => ?_
    have h1 : ∀ᶠ z in (𝒰 : Filter ℂ), z ∈ Qd P e := h𝒰 self_mem_nhdsWithin
    have h2 : ∀ᶠ z in (𝒰 : Filter ℂ), |lv l z| < R :=
      h𝒰 (nhdsWithin_le_nhds ((hlvc p hp0).eventually (gt_mem_nhds hlp)))
    have h3 : ∀ᶠ z in (𝒰 : Filter ℂ), nc P.d z ∈ Wd P Z e := by
      filter_upwards [h1, h2] with z a1 a2 using hWd z a1 a2
    have h𝒰p : Tendsto (fun z => z) (𝒰 : Filter ℂ) (𝓝 p) := h𝒰.trans nhdsWithin_le_nhds
    obtain ⟨u, -, hu⟩ := (isCompact_univ (X := Sph)).ultrafilter_le_nhds (𝒰.map fun z => pt (nc P.d z))
      (by simp)
    have hu' : Tendsto (fun z => pt (nc P.d z)) (𝒰 : Filter ℂ) (𝓝 u) := hu
    have hucl : u ∈ closure (pt '' Wd P Z e) :=
      mem_closure_of_tendsto hu' (by filter_upwards [h3] with z hz using mem_image_of_mem _ hz)
    have huh : u ∈ closure half := closure_mono (image_mono fun w hw => hw.1.1) hucl
    have h4 : Tendsto (fun z => P.d.f (pt (nc P.d z))) (𝒰 : Filter ℂ) (𝓝 (P.d.f u)) := by
      refine (f_cont h u huh).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hu', ?_⟩)
      filter_upwards [h3] with z hz using subset_closure (mem_image_of_mem _ hz.1.1)
    have h5 : Tendsto (fun z => P.d.f (pt (nc P.d z))) (𝒰 : Filter ℂ) (𝓝 (pt p)) := by
      refine (pt_open.continuous.continuousAt.tendsto.comp h𝒰p).congr' ?_
      filter_upwards [h1] with z hz
      rw [(fc_pt h.1 (nc_mem (Qd_dm e hz))).1, fc_nc (Qd_dm e hz)]
      rfl
    have h6 : P.d.f u = pt p := tendsto_nhds_unique h4 h5
    have hun : u ∉ pt '' Wd P Z e := by
      rintro ⟨w, hw, rfl⟩
      refine hp ?_
      rw [(fc_pt h.1 hw.1.1).1] at h6
      exact pt_inj h6 ▸ (fc_Wd h hw).1
    have h7 := hb0 u ⟨hucl, hun⟩ (by rw [h6]; exact band_int h i hp0 hlp)
    exact h7.comp (tendsto_inf.2 ⟨tendsto_comap_iff.2 hu', tendsto_principal.2 h3⟩)
  · -- the oscillation
    have hzb : z ∈ ball z ρ := mem_ball_self hρ
    have hwb : w ∈ ball z ρ := by rw [mem_ball, dist_eq_norm]; linarith
    have hU := (convex_ball z ρ).isPreconnected
    obtain ⟨O, Y, b, L, hO, hOm, hOH, hY, hYi, hLf, hmE, hbB⟩ := side_on h hL hU hzb fun v hv => (hball v hv).1
    obtain ⟨O', Y', b', L', hO', hOm', hOH', hY', hYi', hLf', hmE', hbB'⟩ := side_on h' hL' hU hzb fun v hv =>
      (hswap v (hball v hv).1 (hball v hv).2).1
    have hbdm : ball z ρ ⊆ dm P.d := fun v hv => Qd_dm e (hball v hv).1
    have hbdm' : ball z ρ ⊆ dm P'.d := fun v hv => Qd_dm e' (hswap v (hball v hv).1 (hball v hv).2).1
    have hbW : ∀ v ∈ ball z ρ, nc P.d v ∈ Wd P Z e := fun v hv => hWd v (hball v hv).1 (hball v hv).2
    have hd1 := hncd.mono hbdm
    have hd1' := hncd'.mono hbdm'
    have hi1 : InjOn (nc P.d) (ball z ρ) := fun v hv w hw e => by rw [← fc_nc (hbdm hv), e, fc_nc (hbdm hw)]
    have hi1' : InjOn (nc P'.d) (ball z ρ) := fun v hv w hw e => by rw [← fc_nc (hbdm' hv), e, fc_nc (hbdm' hw)]
    have hlift := lift_two (f₁ := Y ∘ nc P.d) (f₂ := Y' ∘ nc P'.d) (w := w)
      (κ := fun v => L (nc P.d v) - L' (nc P'.d v) - a (nc P.d v)) hρ (hY.comp hd1 hOm) (hYi.comp hi1 hOm)
      (hY'.comp hd1' hOm') (hYi'.comp hi1' hOm')
      (((hLf.1.comp hd1.continuousOn hOm).sub (hLf'.1.comp hd1'.continuousOn hOm')).sub
        (ha.1.comp hd1.continuousOn fun v hv => (hbW v hv).1)) (fun v hv => ?_) hw
    · have ez := fun v (hv : v ∈ ball z ρ) => (hswap v (hball v hv).1 (hball v hv).2).2
      have form : ∀ v ∈ ball z ρ, bb k m m' P P' a (nc P.d v) = b (Y (nc P.d v)) - b' (Y' (nc P'.d v)) -
          chi k * (L (nc P.d v) - L' (nc P'.d v) - a (nc P.d v)) := fun v hv => by
        unfold bb
        rw [← ez v hv, hmE _ (hOm hv), hmE' _ (hOm' hv)]; ring
      show |bb k m m' P P' a (nc P.d w) - bb k m m' P P' a (nc P.d z)| ≤ CO k B
      rw [form w hwb, form z hzb]
      have a1 := abs_le.1 (hbB _ (hOm hwb))
      have a2 := abs_le.1 (hbB _ (hOm hzb))
      have a3 := abs_le.1 (hbB' _ (hOm' hwb))
      have a4 := abs_le.1 (hbB' _ (hOm' hzb))
      have a5 := mul_le_mul_of_nonneg_left hlift (abs_nonneg (chi k))
      rw [← abs_mul] at a5
      have a6 := abs_le.1 a5
      unfold CO
      rw [abs_le]
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a6.1, a6.2]
    · have hvn := isOpen_ball.mem_nhds hv
      have e1 : nc P'.d =ᶠ[𝓝 v] tr P P' ∘ nc P.d := by
        filter_upwards [hvn] with w hw using (hswap w (hball w hw).1 (hball w hw).2).2
      have ht := ha.2 _ (hbW v hv).1
      have hdn := hd1.differentiableAt hvn
      have hdn' := hd1'.differentiableAt hvn
      have hdt : DifferentiableAt ℂ (tr P P') (nc P.d v) := differentiableAt_of_deriv_ne_zero ht.1
      have hnv := isArg_arg (QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd1 hi1 hv)
      refine ⟨L (nc P.d v) + (deriv (nc P.d) v).arg, L' (nc P'.d v) + (a (nc P.d v) + (deriv (nc P.d) v).arg), ?_, ?_,
        by ring⟩
      · rw [deriv_comp v (hY.differentiableAt (hO.mem_nhds (hOm hv))) hdn]
        exact IsArg.mul (hLf.2 _ (hOm hv)) hnv
      · rw [deriv_comp v (hY'.differentiableAt (hO'.mem_nhds (hOm' hv))) hdn', e1.deriv_eq, deriv_comp v hdt hdn]
        exact IsArg.mul (hLf'.2 _ (hOm' hv)) (IsArg.mul ht hnv)

end IGBlueprint.Lib.Wid.N11_1RepNear
