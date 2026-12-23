import IGBlueprint.Lib.N11_1RepNearVan
import IGBlueprint.Lib.N11_1WidRNearHts
import IGBlueprint.Lib.N11_1WidRNearEdg
import IGBlueprint.Lib.N11_1WidRNearPnt
import IGBlueprint.Lib.N11_1WidRNearBet

/-! # Node 11.1 for wider gates, `Near`: the difference of the means is small in the gates -/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open Filter
open Topology
open Set
open Metric
open InnerProductSpace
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
open IGBlueprint.Lib.N11_1FinDefs hiding CapDensity Finish Row Start Starts Starts.bij Starts.bij'
  Starts.casesOn Starts.cont Starts.gen Starts.map Starts.mk Starts.rec Starts.recOn Starts.wall
  Starts.word Starts.zero exists_lft gp_maps initial joint lf nearby_congr obs pushT slab slab_box
open IGBlueprint.Lib.Wid.N11_1FinDefs
open IGBlueprint.Lib.Wid.N11_1FinDec (Van)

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

/-- Each rail has a point near the gates. -/
theorem exists_rails (n : ℕ) : ∃ R₁ : ℝ, 0 < R₁ ∧ ∀ (P : Partition n) (N : ℕ) (B δ : ℝ), P.valid N B δ → ∀ i : Fin n,
    ∀ t : ℝ, (t = 0 ∨ t = Hh) → ∃ p : ℂ, p.re ∈ J ∧ p.im = t ∧ P.place i p ∈ band (Real.log ‖gf P i rCenter‖) R₁ := by
  obtain ⟨M, hM, hlev⟩ := exists_levels (η := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨R₁, hR₁, hrail⟩ := exists_rail M
  refine ⟨R₁, hR₁, fun P N B δ h i t ht => ?_⟩
  have hbo : IsOpen (box J 0 Hh) := isOpen_box isOpen_J 0 Hh
  have hl := hlev (gf P i) (dm P.d) (gate_gt h i).gated (dm_H h.1)
  rw [ct_center] at hl
  have hx : ∀ {x : ℝ}, |x| ≤ 1 / 2 → x ∈ J := fun hx => mem_J.2 (hx.trans_lt (by norm_num))
  rcases ht with rfl | rfl
  · obtain ⟨x, h1, h2⟩ := hrail (gf P i) (P.place i) (Real.log ‖gf P i rCenter‖) (gf_diff h i)
      (fun z hz => dm_H h.1 (gf_mem h i hz)) (fun z hz => place_eq h i hz)
      (fun x hx' => place_cont h i (rail_tall (by simpa using hx hx') (by simp)))
      (hl _ ⟨by simp; norm_num, by simp; linarith [one_le_Hh]⟩).le
    exact ⟨x, by simpa using hx h1, by simp, h2⟩
  · have hG : ∀ x : ℝ, |x| ≤ 1 / 2 → ContinuousWithinAt (fun z => P.place i (turn z)) (box J 0 Hh) (x : ℂ) :=
      fun x hx' => by
        have h3 : ContinuousWithinAt (P.place i) (box J 0 Hh) (turn x) :=
          place_cont h i (rail_tall (by rw [turn_re]; exact neg_J.2 (by simpa using hx hx')) (by rw [turn_im]; simp))
        exact h3.tendsto.comp turn_tend
    obtain ⟨x, h1, h2⟩ := hrail (fun z => gf P i (turn z)) (fun z => P.place i (turn z)) (Real.log ‖gf P i rCenter‖)
      ((gf_diff h i).comp ((differentiable_const _).sub differentiable_id).differentiableOn fun z hz => turn_box hz)
      (fun z hz => dm_H h.1 (gf_mem h i (turn_box hz))) (fun z hz => place_eq h i (turn_box hz))
      hG (hl _ ⟨by rw [turn_re]; simp; norm_num, by rw [turn_im]; simp; linarith [one_le_Hh]⟩).le
    refine ⟨turn x, ?_, by rw [turn_im]; simp, h2⟩
    rw [turn_re]; exact neg_J.2 (by simpa using hx h1)

/-- **The difference of the means is small.** -/
theorem near_van (n : ℕ) {k B ε : ℝ} (hk : 0 < k) (hB : 0 < B) (hε : 0 < ε) : ∃ R₀ : ℝ, 0 < R₀ ∧
    ∀ (R : ℝ) (P P' : Partition n) (N : ℕ) (δ : ℝ) (e e' : Curve) (K K' : Measure HField) (m m' : ℂ → ℝ),
      R₀ ≤ R → P.valid N B δ → P'.valid N B δ → (∀ i, EqOn (P.place i) (P'.place i) withRails) →
      P.d.agrees P'.d (P.nearby R) → Law k P e K m → Law k P' e' K' m' →
      Bank k (P.nearby R) P P' e e' m m' → ∀ i, Van ε fun z => Ei k P m i z - Ei k P' m' i z := by
  have hlam : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk)
  have hKR := KW_pos
  have hpi := Real.pi_pos
  have hkd := QuantumZipper.CA.Koebe.koebeDistExp_pos
  have hKB := KB_pos
  have hCE : 0 ≤ 2 * CE k B := by unfold CE; positivity
  have hCO : 0 ≤ CO k B := by unfold CO; positivity
  obtain ⟨η, hη, hη1, ε', hε', hedge⟩ := exists_edge (chi k) hCE hε
  obtain ⟨M, hM, hlev⟩ := exists_levels hη (hη1.trans (by norm_num))
  obtain ⟨R₁, hR₁, hrails⟩ := exists_rails n
  obtain ⟨R₂, hR₂, hbig⟩ := cosh_big (√2 * (KB * CO k B) * Real.cosh (M / 2) / ε')
  refine ⟨max R₁ (max (M + 3) (R₂ + 2)), by positivity, fun R P P' N δ e e' K K' m m' hR h h' hpl ha hL hL' hb i => ?_⟩
  have hR1 : R₁ ≤ R := (le_max_left _ _).trans hR
  have hR2 : M + 3 ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hR3 : R₂ + 2 ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  obtain ⟨hbij, a, hal, hbh, hb0⟩ := hb
  obtain ⟨τ, hτ, hτl⟩ := exists_top h i
  obtain ⟨τ', hτ', hτl'⟩ := exists_top h' i
  have g1 := gate_mean h hL i hτl
  have g2 := gate_mean h' hL' i hτl'
  have hht : ∀ p : ℂ, p.re ∈ J → (p.im = 0 ∨ p.im = Hh) →
      P.d.w.heights k (gp P i p).re = P'.d.w.heights k (gp P' i p).re := fun p h1 h2 => by
    obtain ⟨p', b1, b2, b3⟩ := hrails P N B δ h i p.im h2
    rw [heights_rail h i h2 h1 rfl b1 b2, heights_rail h' i h2 h1 rfl b1 b2]
    refine match_heights h h' hpl ha i b1 (by rw [b2]; exact h2) (mem_iUnion.2 ⟨i, ?_⟩)
    have e1 : level (P.place i rCenter) = Real.log ‖gf P i rCenter‖ := by
      rw [place_eq h i center_box]; rfl
    rw [e1]
    exact band_le hR1 b3
  have hzb := beta_zb h h' ha.1 hL hL' hbij hal hbh hb0 i
  set l := Real.log ‖gf P i rCenter‖ with hl
  have hlv : ∀ z ∈ inn η, |lv l (gf P i z)| < M := fun z hz => by
    have := hlev (gf P i) (dm P.d) (gate_gt h i).gated (dm_H h.1) z hz
    rwa [ct_center] at this
  have hinn : ∀ z ∈ inn η, z ∈ box J 0 Hh := fun z hz => inn_box hη (hη1.trans (by norm_num)) hz
  have hQ : ∀ z ∈ inn η, gf P i z ∈ Qd P e := fun z hz => gate_Qd h hL.off i (hinn z hz)
  have hne : ∀ z ∈ inn η, gf P i z ≠ 0 := fun z hz h0 => by
    have h1 : (0 : ℝ) < (gf P i z).im := Qd_H h e (hQ z hz)
    rw [h0] at h1; exact lt_irrefl _ h1
  have hint : ∀ z ∈ inn η, pt (gf P i z) ∈ interior (P.nearby R) := fun z hz =>
    band_int h i (hne z hz) ((hlv z hz).trans (by linarith))
  have hWd : ∀ z ∈ inn η, gp P i z ∈ Wd P (P.nearby R) e := fun z hz => by
    have := nc_Wd h (hQ z hz) (hint z hz)
    rwa [nc_gf h i (hinn z hz)] at this
  have htr : ∀ z ∈ inn η, tr P P' (gp P i z) = gp P' i z := fun z hz => by
    have h1 := ((Qd_swap h h' ha.1 hbij (hint z hz)).1 (hQ z hz)).2
    rw [nc_gf h i (hinn z hz), gf_congr hpl i (hinn z hz), nc_gf h' i (hinn z hz)] at h1
    exact h1.symm
  -- the shift
  set κ : ℂ → ℝ := fun z => a (gp P i z) + lf P i z - lf P' i z with hκ
  have hbo : IsOpen (box J 0 Hh) := isOpen_box isOpen_J 0 Hh
  have hWo : IsOpen (wn P (P.nearby R)) := by
    have h1 : ContinuousOn (P.d.f ∘ pt) IGBlueprint.H :=
      ((f_cont h).mono subset_closure).comp pt_open.continuous.continuousOn (mapsTo_image _ _)
    exact h1.isOpen_inter_preimage QuantumZipper.isOpen_H isOpen_interior
  have hκi : ∀ z ∈ inn η, ∃ s : ℤ, κ z = s * (2 * Real.pi) := fun z hz => by
    have hz' := hinn z hz
    have ht := hal.2 _ (hWd z hz).1
    have hgd := (gp_rail h i).diff.differentiableAt (hbo.mem_nhds hz')
    have e1 : gp P' i =ᶠ[𝓝 z] tr P P' ∘ gp P i := by
      have h1 : ∀ᶠ w in 𝓝 z, gp P i w ∈ wn P (P.nearby R) :=
        hgd.continuousAt.eventually (hWo.mem_nhds (hWd z hz).1)
      filter_upwards [h1, hbo.mem_nhds hz'] with w hw hwb
      have h3 := fc_tr h h' ha.1 hw
      rw [← gf_eq h i (box_tall hwb), gf_congr hpl i hwb, gf_eq h' i (box_tall hwb)] at h3
      exact ((fc_inj h'.1) h3.1 (gp_up h' i hwb) h3.2).symm
    have h2 : IsArg (a (gp P i z) + lf P i z) (deriv (gp P' i) z) := by
      rw [e1.deriv_eq, deriv_comp z (differentiableAt_of_deriv_ne_zero ht.1) hgd]
      exact IsArg.mul ht ((lf_spec h i).arg z hz')
    exact h2.int ((lf_spec h' i).arg z hz')
  have hct := ct_inn (η := η) (hη1.trans (by norm_num))
  obtain ⟨s, hs⟩ := hκi _ hct
  have hκc : ContinuousOn κ (inn η) :=
    ((hal.1.comp ((gp_rail h i).diff.continuousOn.mono hinn) fun z hz => (hWd z hz).1).add
      ((lf_spec h i).cont.mono hinn)).sub ((lf_spec h' i).cont.mono hinn)
  have hκs : ∀ z ∈ inn η, κ z = s * (2 * Real.pi) := fun z hz =>
    (int_const (inn_convex η).isPreconnected hκc hκi hz hct).trans hs
  obtain ⟨s₁, hs₁⟩ : ∃ s₁ : ℤ, τ' - τ = s₁ * (2 * Real.pi) := by
    rcases hτ with rfl | rfl <;> rcases hτ' with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨-1, by push_cast; ring⟩
    · exact ⟨1, by push_cast; ring⟩
    · exact ⟨0, by simp⟩
  have hJ : ∀ {p : ℂ}, |p.re| < 7 / 2 → p.re ∈ J := fun hp => mem_J.2 (hp.trans (by norm_num))
  refine hedge _ s s₁ (fun z hz => (g1.harm z hz).sub (g2.harm z hz)) (fun z hz hx => ?_) (fun p hp hp' => ?_)
    (fun p hp hp' => ?_) fun z hz => ?_
  · refine (abs_sub _ _).trans ?_
    linarith [g1.le z hz hx, g2.le z hz hx]
  · have h1 := (g1.low p (hJ hp) hp').sub (g2.low p (hJ hp) hp')
    rwa [hht p (hJ hp) (Or.inl hp'), sub_self] at h1
  · have h1 := (g1.top p (hJ hp) hp').sub (g2.top p (hJ hp) hp')
    rw [hht p (hJ hp) (Or.inr hp')] at h1
    refine h1.trans (le_of_eq ?_)
    congr 1
    rw [← hs₁]; ring
  · have h1 := hzb.decay hCO (hQ z hz) ((hlv z hz).trans (by linarith))
    have e1 : (bb k m m' P P' a ∘ nc P.d) (gf P i z) =
        Ei k P m i z - Ei k P' m' i z + chi k * (s * (2 * Real.pi)) := by
      rw [← hκs z hz, Function.comp_apply, nc_gf h i (hinn z hz)]
      unfold bb Ei
      rw [htr z hz]; simp only [hκ]; ring
    rw [e1] at h1
    refine h1.trans ?_
    have h2 := hbig (R - 2) (by linarith)
    have h3 := Real.cosh_pos ((R - 2) / 2)
    have h4 : Real.cosh (lv l (gf P i z) / 2) ≤ Real.cosh (M / 2) := by
      rw [Real.cosh_le_cosh, abs_div, abs_div]
      exact div_le_div_of_nonneg_right ((hlv z hz).le.trans (le_abs_self _)) (abs_nonneg _)
    rw [div_le_iff₀ h3]
    rw [div_le_iff₀ hε'] at h2
    have h5 : √2 * (KB * CO k B) * Real.cosh (lv l (gf P i z) / 2) ≤ √2 * (KB * CO k B) * Real.cosh (M / 2) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    linarith

end IGBlueprint.Lib.Wid.N11_1RepNear
