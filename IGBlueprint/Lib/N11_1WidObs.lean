import IGBlueprint.Lib.N11_1FinObs
import IGBlueprint.Lib.N11_1WidGDefs

/-! # Node 11.1 for wider gates: the observation is a measurable function of the field -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open ProbabilityTheory
open Set
open Filter
open Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.Wid.N11_1FinDefs

open IGBlueprint.Lib.N11_1FinDefs

variable [Tall]

open IGBlueprint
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

/-- The lift of the argument of the derivative exists. -/
theorem exists_lft {P : ℂ → ℂ} (h : Rail P) : ∃ a, Lft P a := by
  have hU : IsOpen (box J (-Hh) Hh) := isOpen_box isOpen_J _ _
  have hcv : Convex ℝ (box J (-Hh) Hh) := convex_box (convex_Ioo _ _) _ _
  have hdc : ContinuousOn (deriv (rf P)) (box J (-Hh) Hh) :=
    ((h.rdiff.deriv hU).continuousOn)
  have hd0 : ∀ z ∈ box J (-Hh) Hh, deriv (rf P) z ≠ 0 := fun z hz =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn hU h.rdiff h.rinj hz
  obtain ⟨l, hl, he⟩ := IGBlueprint.Lib.N29_5Fin.exists_log_convex hcv hU ⟨q, q_box⟩ hdc hd0
  have hZ : ∀ x ∈ J, ∃ n : ℤ, (l (x : ℂ)).im = n * (2 * Real.pi) := fun x hx => by
    have h1 := isArg_exp (l (x : ℂ))
    rw [he _ (real_box hx)] at h1
    obtain ⟨h2, h3⟩ := h.dpos hx
    have h4 : IsArg 0 (deriv (rf P) (x : ℂ)) := by
      have := isArg_arg (hd0 _ (real_box hx))
      rwa [Complex.arg_eq_zero_iff.2 ⟨h2.le, h3⟩] at this
    obtain ⟨n, hn⟩ := h1.int h4
    exact ⟨n, by linarith⟩
  have hcJ : ContinuousOn (fun x : ℝ => (l (x : ℂ)).im) J :=
    Complex.continuous_im.comp_continuousOn (hl.comp Complex.continuous_ofReal.continuousOn
      fun x hx => real_box hx)
  have hconst : ∀ x ∈ J, (l (x : ℂ)).im = (l ((0 : ℝ) : ℂ)).im := fun x hx =>
    int_const (isPreconnected_Ioo) hcJ hZ hx box_J_ne
  obtain ⟨n, hn⟩ := hZ 0 box_J_ne
  refine ⟨fun z => (l z).im - (l ((0 : ℝ) : ℂ)).im, ⟨?_, fun z hz => ?_, fun x hx => ?_⟩⟩
  · exact (Complex.continuous_im.comp_continuousOn (hl.mono box_wide)).sub continuousOn_const
  · have h1 := isArg_exp (l z)
    rw [he z (box_wide hz), Rail.deriv_up hz.2.1] at h1
    refine ⟨h1.1, ?_⟩
    have e : Complex.exp (((l z).im - (l ((0 : ℝ) : ℂ)).im : ℝ) * Complex.I) =
        Complex.exp ((l z).im * Complex.I) := by
      rw [hn, show (((l z).im - n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
        (l z).im * Complex.I - n * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
    exact h1.2.trans (by rw [e])
  · have h1 : Tendsto (fun z => (l z).im) (𝓝[box J 0 Hh] (x : ℂ)) (𝓝 (l (x : ℂ)).im) :=
      (Complex.continuous_im.tendsto _).comp
        (((hl _ (real_box hx)).mono_left (nhdsWithin_mono _ box_wide)))
    have h2 := h1.sub_const (l ((0 : ℝ) : ℂ)).im
    rwa [hconst x hx, sub_self] at h2

variable {n : ℕ} {P : Partition n} {N : ℕ} {B δ k : ℝ}

theorem lf_spec (h : P.valid N B δ) (i : Fin n) : Lft (gp P i) (lf P i) :=
  Classical.epsilon_spec (exists_lft (gp_rail h i))

theorem slab_box : points slab ⊆ box J 0 Hh := fun z hz =>
  ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩

theorem gp_diff (h : P.valid N B δ) (i : Fin n) : DifferentiableOn ℂ (gp P i) (points slab) :=
  (gp_rail h i).diff.mono slab_box

theorem gp_inj (h : P.valid N B δ) (i : Fin n) : InjOn (gp P i) (points slab) :=
  (gp_rail h i).inj.mono (slab_box.trans box_tall)

theorem gp_maps (h : P.valid N B δ) (i : Fin n) : MapsTo (gp P i) (points slab) IGBlueprint.H :=
  fun _ hz => gp_up h i (slab_box hz)

theorem gp_deriv (h : P.valid N B δ) (i : Fin n) : ∀ z ∈ points slab, deriv (gp P i) z ≠ 0 :=
  fun _ hz => QuantumZipper.CA.deriv_ne_zero_of_injOn slab.isOpen (gp_diff h i) (gp_inj h i) hz

theorem lf_cont (h : P.valid N B δ) (i : Fin n) : ContinuousOn (lf P i) (points slab) :=
  (lf_spec h i).cont.mono slab_box

/-- The observation of one gate at one test. -/
theorem obs_eq (h : P.valid N B δ) (i : Fin n) : ∃ T : Test slab → HTest,
    (∀ φ, tsupport (T φ : ℂ → ℝ) ⊆ gp P i '' points slab) ∧
    (∀ (u : HField) (φ : Test slab), obs k P u i φ = u (T φ) + ∫ z, -chi k * lf P i z * φ z) ∧
    (∀ (u : ℂ → ℝ) (φ : Test slab), ∫ y, u y * T φ y = ∫ z, u (gp P i z) * φ z) ∧
    ∀ (φ : Test slab), ∀ z ∈ points slab, T φ (gp P i z) * ‖deriv (gp P i) z‖ ^ 2 = φ z :=
  N4_1.pullAdd_eq (gp_diff h i) (gp_inj h i) (gp_maps h i) (gp_deriv h i)
    (continuousOn_const.mul (lf_cont h i))

theorem pushT_spec (h : P.valid N B δ) (i : Fin n) (φ : Test slab) :
    tsupport (pushT P i φ : ℂ → ℝ) ⊆ gp P i '' points slab ∧
      ∀ z ∈ points slab, pushT P i φ (gp P i z) * ‖deriv (gp P i) z‖ ^ 2 = φ z := by
  obtain ⟨T, h1, -, -, h2⟩ := obs_eq (k := 1) h i
  exact Classical.epsilon_spec (p := fun ψ : HTest => tsupport ψ ⊆ gp P i '' points slab ∧
    ∀ z ∈ points slab, ψ (gp P i z) * ‖deriv (gp P i) z‖ ^ 2 = φ z) ⟨T φ, h1 φ, h2 φ⟩

theorem obs_apply (h : P.valid N B δ) (i : Fin n) (u : HField) (φ : Test slab) :
    obs k P u i φ = u (pushT P i φ) - chi k * ∫ z, lf P i z * φ z := by
  obtain ⟨T, h1, h2, -, h3⟩ := obs_eq (k := k) h i
  have e : T φ = pushT P i φ := test_ext (gp_deriv h i) (h1 φ) (pushT_spec h i φ).1 (h3 φ)
    (pushT_spec h i φ).2
  rw [h2, e, ← integral_const_mul, sub_eq_add_neg, ← integral_neg]
  congr 2
  funext z
  ring

theorem int_pushT (h : P.valid N B δ) (i : Fin n) (u : ℂ → ℝ) (φ : Test slab) :
    ∫ y, u y * pushT P i φ y = ∫ z, u (gp P i z) * φ z := by
  obtain ⟨T, h1, -, h4, h3⟩ := obs_eq (k := 1) h i
  have e : T φ = pushT P i φ := test_ext (gp_deriv h i) (h1 φ) (pushT_spec h i φ).1 (h3 φ)
    (pushT_spec h i φ).2
  rw [← e, h4]

theorem measurable_obs (h : P.valid N B δ) : Measurable (obs k P) :=
  measurable_pi_iff.2 fun i => N4_1.measurable_pullAdd (gp_diff h i) (gp_inj h i) (gp_maps h i)
    (gp_deriv h i) (continuousOn_const.mul (lf_cont h i))

end IGBlueprint.Lib.Wid.N11_1FinDefs
