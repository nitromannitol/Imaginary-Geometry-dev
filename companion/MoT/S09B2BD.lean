import MoT.S09B2BC
import MoT.S05M4C
import MoT.S09D2H

/-!
# Piece 9b2b, part D: one sample of the coupling, the tests in the area-one charts converge (`12-inward.tex` lines 66 to 70 and 80 to 85)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09B2B

open Anc S09D2

variable {γ : ℝ}

/-- Two fields which differ on `O` by a continuous function, in a chart which carries the support of the test into `O`. -/
theorem test_part {O V U : Window} (hO : O ≤ U) {p q : Fld U} {w : ℂ → ℝ} (hw : ContinuousOn w (points O))
    (h : restrictField O p = restrictField O q + regular O w) {η : ℂ → ℂ} (hη : Conf η V U) (φ : Test V) (hm : MapsTo η (tsupport φ) (points O)) :
    chg γ V η p φ = chg γ V η q φ + ∫ z, w (η z) * φ z := by
  let W : Window := ⟨points V ∩ η ⁻¹' points O, hη.diff.continuousOn.isOpen_inter_preimage V.isOpen O.isOpen⟩
  have hW : W ≤ V := fun _ hz => hz.1
  let φ' : Test W := ⟨φ, φ.contDiff, φ.hasCompactSupport, fun z hz => ⟨φ.tsupport_subset hz, hm hz⟩⟩
  have e : asTest V φ' = φ := DFunLike.ext _ _ fun z => S03F1.asTest_apply hW φ' z
  have cW : Conf η W O := ⟨hη.diff.mono fun _ hz => hz.1, hη.inj.mono fun _ hz => hz.1, fun _ hz => hz.2⟩
  have key : ∀ p : Fld U, chg γ V η p φ = chg γ W η (restrictField O p) φ' := fun p => by
    rw [S03S2.chg_rest γ cW hO, ← S03S2.rest_chg γ hη hW, S03F1.restrict_eval hW, e]
  have hc : ContinuousOn (fun z => w (η z)) (points W) := hw.comp cW.diff.continuousOn cW.maps
  rw [key, key, h, S03S2.chg_add γ cW _ hw, S03S2.add_app, S03S2.reg_apply (S03S2.loc_cont hc)]
  rfl

theorem unit_eq (h : HField) : unitChart γ .area h = dl γ (scaleOf (fun a => qArea γ h (Metric.ball 0 a)) ⊤ 1) h := by
  unfold unitChart
  rw [show Anc.Gauge.area.size γ univ h = fun a => qArea γ h (Metric.ball 0 a) from funext fun a => S05M4.size_area γ h a, S05M4.rescale_eq]
  rfl

variable {f : HField} {K : ℕ → HField} {D B : ℕ → ℝ} {w : ℕ → ℂ → ℝ}

/-- **The tests in the area-one charts converge.** -/
theorem Close.test_lim (N : Close γ f K D B w) (hγ : γ ∈ Ioo 0 2) (φ : Test hWin) :
    Tendsto (fun j => unitChart γ .area (K j) φ) atTop (𝓝 (unitChart γ .area f φ)) := by
  obtain ⟨s, hs, e, hl⟩ := N.scale hγ
  set σ : ℕ → ℝ := fun j => scaleOf (fun a => qArea γ (K j) (Metric.ball 0 a)) ⊤ 1 with hσ
  have h1 := tendsto_dl (γ := γ) f φ hs hl
  rw [unit_eq, e]
  -- the support is at a positive distance from zero
  obtain ⟨m, hm, hmK⟩ : ∃ m : ℝ, 0 < m ∧ ∀ z ∈ tsupport φ, m ≤ ‖z‖ := by
    rcases (tsupport φ).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun z hz => by rw [h] at hz; exact hz.elim⟩
    · obtain ⟨z₀, h1, h2⟩ := φ.hasCompactSupport.isCompact.exists_isMinOn h continuous_norm.continuousOn
      refine ⟨_, norm_pos_iff.2 fun h0 => ?_, fun z hz => h2 hz⟩
      have : 0 < z₀.im := φ.tsupport_subset h1
      simp [h0] at this
  have hz : Tendsto (fun j => Real.exp (-D j / 2)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp N.far).atBot_div_const two_pos)
  have hsm : 0 < s / 2 * m := by positivity
  have hint : Integrable fun z => φ z := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  -- the correction in the chart
  have main : ∀ᶠ j in atTop, unitChart γ .area (K j) φ = dl γ (σ j / Real.exp (D j)) f φ + ∫ z, w j (mulChart (σ j : ℂ) z) * φ z ∧
      |∫ z, w j (mulChart (σ j : ℂ) z) * φ z| ≤ del D B j * ∫ z, |φ z| := by
    filter_upwards [N.agree, N.far.eventually_ge_atTop 2, hl.eventually (lt_mem_nhds (half_lt_self hs)), hz.eventually (gt_mem_nhds hsm)] with j h2 h3 h4 h5
    have hE := Real.exp_pos (D j)
    have hpos : 0 < σ j := by have := (half_pos hs).trans h4; rwa [lt_div_iff₀ hE, zero_mul] at this
    have hc := conf_mul_half hpos
    have hbig : ∀ z ∈ tsupport φ, Real.exp (D j / 2) ≤ ‖mulChart (σ j : ℂ) z‖ := fun z hz => by
      have hhalf : Real.exp (D j) * Real.exp (-D j / 2) = Real.exp (D j / 2) := by rw [← Real.exp_add]; congr 1; ring
      show _ ≤ ‖(σ j : ℂ) * z‖
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, ← hhalf]
      have h6 : s / 2 * Real.exp (D j) < σ j := (lt_div_iff₀ hE).1 h4
      calc Real.exp (D j) * Real.exp (-D j / 2) ≤ Real.exp (D j) * (s / 2 * m) := mul_le_mul_of_nonneg_left h5.le hE.le
        _ = s / 2 * Real.exp (D j) * m := by ring
        _ ≤ σ j * ‖z‖ := mul_le_mul h6.le (hmK z hz) hm.le hpos.le
    have him : ∀ z ∈ tsupport φ, 0 < (mulChart (σ j : ℂ) z).im := fun z hz => hc.maps (φ.tsupport_subset hz)
    constructor
    · rw [unit_eq]
      have := test_part (γ := γ) out_le (N.cont j) h2 hc φ fun z hz =>
        mem_out.2 ⟨him z hz, (Real.one_lt_exp_iff.2 (by linarith)).trans_le (hbig z hz)⟩
      refine this.trans ?_
      congr 1
      show dl γ (σ j) (dl γ (Real.exp (-D j)) f) φ = _
      rw [dl_dl hpos (Real.exp_pos _), Real.exp_neg, inv_mul_eq_div]
    · rw [← integral_const_mul, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (hint.abs.const_mul _) (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hz : φ z = 0
      · simp [hz]
      · have hz' := subset_tsupport φ hz
        exact mul_le_mul_of_nonneg_right (N.bd_del h3 (him z hz') (hbig z hz')) (abs_nonneg _)
  have h2 : Tendsto (fun j => ∫ z, w j (mulChart (σ j : ℂ) z) * φ z) atTop (𝓝 0) := by
    have := N.del_lim.mul_const (∫ z, |φ z|)
    rw [zero_mul] at this
    exact squeeze_zero_norm' (main.mono fun j hj => hj.2) this
  have := h1.add h2
  rw [add_zero] at this
  exact this.congr' (main.mono fun j hj => hj.1.symm)

end MoT.S09B2B
