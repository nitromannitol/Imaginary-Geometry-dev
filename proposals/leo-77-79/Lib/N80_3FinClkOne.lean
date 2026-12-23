import IGBlueprint.Lib.N80_3FinClkMid
import IGBlueprint.Lib.N8_2ArcFarChart

/-!
# Node 80.3: modulus against capacity for one cut

`one_cut`: for a cut of large modulus with outer data `M`, `modulus + time` is within 1/4 of the logarithm of `|M.diskChart'(0)|`.
On the middle line of the strip both coordinates are small, so both charts are linear there up to a small error; then take the mean.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace IGBlueprint.Lib.N80_3Fin.Clk

open N77_4Cht (openStrip Equiv' mean mean_le mean_nonneg)
open Edg

local notation "per" => N77_4Cht.period

/-- A function with `f 0 = 0` and nonzero derivative at 0: `log |f z| - log |z|` is close to `log |f' 0|`. -/
theorem log_near {f : ℂ → ℂ} (hd : DifferentiableAt ℂ f 0) (h0 : f 0 = 0) (hne : deriv f 0 ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ z : ℂ, z ≠ 0 → ‖z‖ < ρ → |Real.log ‖f z‖ - Real.log ‖z‖ - Real.log ‖deriv f 0‖| ≤ ε := by
  have h1 := hd.hasDerivAt.tendsto_slope
  have h2 : Tendsto (fun z => Real.log ‖slope f 0 z‖) (𝓝[≠] 0) (𝓝 (Real.log ‖deriv f 0‖)) :=
    (Real.continuousAt_log (norm_ne_zero_iff.2 hne)).tendsto.comp h1.norm
  have h3 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), slope f 0 z ≠ 0 := h1.eventually_ne hne
  obtain ⟨ρ, hρ, h4⟩ := Metric.mem_nhdsWithin_iff.1 ((h2.eventually (Metric.closedBall_mem_nhds _ hε)).and h3)
  refine ⟨ρ, hρ, fun z hz hzr => ?_⟩
  obtain ⟨h5, h6⟩ := h4 ⟨mem_ball_zero_iff.2 hzr, hz⟩
  have e : slope f 0 z = z⁻¹ * f z := by rw [slope_def_field, h0]; ring
  change dist _ _ ≤ ε at h5
  rw [Real.dist_eq, e, norm_mul, norm_inv] at h5
  rw [e] at h6
  have h7 : f z ≠ 0 := right_ne_zero_of_mul h6
  rw [Real.log_mul (inv_ne_zero (norm_ne_zero_iff.2 hz)) (norm_ne_zero_iff.2 h7), Real.log_inv] at h5
  rwa [show Real.log ‖f z‖ - Real.log ‖z‖ = -Real.log ‖z‖ + Real.log ‖f z‖ by ring]

/-- The Koebe constant of `koebe_near`. -/
def nearC : ℝ := 2 * QuantumZipper.CA.Koebe.koebeGrowthConst + 2

theorem nearC_pos : 0 < nearC := by unfold nearC; have := QuantumZipper.CA.Koebe.koebeGrowthConst_pos; positivity

/-- The same for the reciprocal exterior chart, with one constant for all hulls. -/
theorem log_near_ext {e : PlaneRay} (he : e.generated) (t : ℝ) {v : ℂ} (hv : v ≠ 0) (h1 : ‖v‖ ≤ 1 / 2) (h2 : nearC * ‖v‖ ≤ 1 / 16) :
    |Real.log ‖N21_3.recipChart (e.inv t) v‖ - Real.log ‖v‖ + t| ≤ 1 / 8 := by
  have hf := rec_disk he t
  have h0 := N74_1Ray.zero_mem_trace e t
  set h := N21_3.recipChart (e.inv t) with hh
  have hder : deriv h 0 = (Real.exp (-t) : ℂ) := hf.2.2
  have key := N8_2Arc.koebe_near one_pos (N21_3.differentiableOn_recipChart hf h0) (N21_3.injOn_recipChart hf h0)
    (N21_3.recipChart_zero hf) (w := v) h1
  rw [← hh, hder, div_one, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at key
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hE := Real.exp_pos (-t)
  have hk : ‖h v - (Real.exp (-t) : ℂ) * v‖ ≤ 1 / 16 * (Real.exp (-t) * ‖v‖) := by
    refine key.trans ?_
    calc _ = (nearC * ‖v‖) * (Real.exp (-t) * ‖v‖) := by unfold nearC; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
  have hn : ‖(Real.exp (-t) : ℂ) * v‖ = Real.exp (-t) * ‖v‖ := by rw [norm_mul, norm_real, Real.norm_of_nonneg hE.le]
  have hp : 0 < Real.exp (-t) * ‖v‖ := by positivity
  have a1 : ‖h v‖ ≤ 17 / 16 * (Real.exp (-t) * ‖v‖) := by
    have := norm_sub_norm_le (h v) ((Real.exp (-t) : ℂ) * v); rw [hn] at this; linarith
  have a2 : 15 / 16 * (Real.exp (-t) * ‖v‖) ≤ ‖h v‖ := by
    have := norm_sub_norm_le ((Real.exp (-t) : ℂ) * v) (h v); rw [hn, norm_sub_rev] at this; linarith
  have hpos : 0 < ‖h v‖ := by linarith
  have l0 : Real.log (Real.exp (-t) * ‖v‖) = -t + Real.log ‖v‖ := by rw [Real.log_mul hE.ne' hvn.ne', Real.log_exp]
  have l1 := Real.log_le_log hpos a1
  have l2 := Real.log_le_log (by positivity) a2
  rw [Real.log_mul (by norm_num) hp.ne', l0] at l1 l2
  have l3 : Real.log (17 / 16) ≤ 1 / 8 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have l4 : -(1 / 8) ≤ Real.log (15 / 16) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 15 / 16 by norm_num)
    exact le_trans (by norm_num) this
  rw [abs_le]; constructor <;> linarith

theorem norm_exp_neg (z : ℂ) : ‖exp (-z)‖ = Real.exp (-z.re) := by rw [norm_exp, neg_re]

theorem mean_sub {G H : ℂ → ℂ} {x : ℝ} (hG : Continuous fun y : ℝ => G (x + y * Complex.I)) (hH : Continuous fun y : ℝ => H (x + y * Complex.I)) :
    mean (fun w => G w - H w) x = mean G x - mean H x := by
  unfold N77_4Cht.mean
  have h1 : Continuous fun y : ℝ => (G (x + y * Complex.I)).re := continuous_re.comp hG
  have h2 : Continuous fun y : ℝ => (H (x + y * Complex.I)).re := continuous_re.comp hH
  rw [← intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  simp only [sub_re]

/-- **One cut.** -/
theorem one_cut {M : OuterObservation} (hM : M.good) : ∃ s₁ : ℝ, 8 * π ≤ s₁ ∧ ∀ (I : AnnularCut) (e : PlaneRay), I.marked → I.outer = M →
    e.generated → I.stub = e.prefixTo I.time → s₁ ≤ I.modulus → |I.modulus + I.time - Real.log ‖deriv (Xm M) 0‖| ≤ 1 / 4 := by
  have hb0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hX0 : Xm M 0 = 0 := by show value (M.diskChart (pt 0)) = 0; rw [hM.2.2.1]; rfl
  obtain ⟨ρ, hρ, hX⟩ := log_near ((dif_Xm hM).differentiableAt (isOpen_ball.mem_nhds hb0)) hX0
    (QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn isOpen_ball (dif_Xm hM) (inj_Xm hM) hb0) (show (0 : ℝ) < 1 / 8 by norm_num)
  -- the threshold
  have hsm : ∀ᶠ s : ℝ in atTop, Real.exp (-(s / 6)) < min ρ (min (1 / 2) (1 / (16 * nearC))) := by
    have h1 : Tendsto (fun s : ℝ => Real.exp (-(s / 6))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const (by norm_num))
    exact h1.eventually (gt_mem_nhds (lt_min hρ (lt_min (by norm_num) (by have := nearC_pos; positivity))))
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 hsm
  refine ⟨max (8 * π) s₀, le_max_left _ _, fun I e hI hIM he hst hs => ?_⟩
  subst hIM
  have hm8 : 8 * π ≤ I.modulus := (le_max_left _ _).trans hs
  have hsml := hs₀ _ ((le_max_right _ _).trans hs)
  have hm : 1 ≤ I.modulus := by linarith [Real.pi_gt_three]
  have hx : I.modulus / 2 ∈ Ioo 0 I.modulus := ⟨by linarith, by linarith⟩
  have hl := strip_line hx
  obtain ⟨A, hA, hAe⟩ := inner_uni hI he hst hm
  obtain ⟨F, hF, hFe⟩ := outer_uni hI hm
  set Z : ℂ → ℂ := fun w => (I.modulus : ℂ) - F (I.modulus - w) with hZ
  set c := I.modulus + I.time - Real.log ‖deriv (Xm I.outer) 0‖ with hc
  have key : ∀ w : ℂ, w.re = I.modulus / 2 → |c + ((A w).re - (Z w).re)| ≤ 1 / 4 := by
    intro w hw
    have hwS := hl w hw
    have hfl : ((I.modulus : ℂ) - w).re = I.modulus / 2 := by rw [sub_re, ofReal_re, hw]; ring
    have b1 := hA.mid hm8 hw
    have b2 := hF.mid hm8 hfl
    -- the disk coordinate
    have hz := hFe _ (flip_mem hwS)
    rw [show (I.modulus : ℂ) - (I.modulus - w) = w by ring] at hz
    have hzn : ‖I.diskLog w‖ = Real.exp (-(F (I.modulus - w)).re) := by rw [← hz, norm_exp_neg]
    have hzm := diskLog_mem hI hwS
    have hzr : ‖I.diskLog w‖ < ρ := by
      rw [hzn]
      exact ((Real.exp_le_exp.2 (by linarith)).trans_lt hsml).trans_le (min_le_left _ _)
    have c1 := hX _ hzm.1 hzr
    have e1 : Xm I.outer (I.diskLog w) = Pl I w := (disk_spec hI.1 (pt_Pl hI hwS).2.1).2
    rw [e1, hzn, Real.log_exp] at c1
    -- the exterior coordinate
    obtain ⟨-, -, d1, d2⟩ := gq_spec he _ (Pl_ext hI he hst hwS)
    have hvn : ‖gq e I.time (Pl I w)‖ = Real.exp (-(A w).re) := by rw [← hAe w hwS, norm_exp_neg]
    have hvs : ‖gq e I.time (Pl I w)‖ < min (1 / 2) (1 / (16 * nearC)) := by
      rw [hvn]
      exact ((Real.exp_le_exp.2 (by linarith)).trans_lt hsml).trans_le (min_le_right _ _)
    have c2 := log_near_ext he I.time d1 (hvs.le.trans (min_le_left _ _)) (by
      have h1 := hvs.le.trans (min_le_right _ _)
      calc nearC * _ ≤ nearC * (1 / (16 * nearC)) := mul_le_mul_of_nonneg_left h1 nearC_pos.le
        _ = 1 / 16 := by have := nearC_pos.ne'; field_simp)
    rw [d2, hvn, Real.log_exp, norm_inv, Real.log_inv] at c2
    have e3 : (Z w).re = I.modulus - (F (I.modulus - w)).re := by rw [hZ]; simp
    rw [e3, hc]
    rw [abs_le] at c1 c2 ⊢
    constructor <;> linarith [c1.1, c1.2, c2.1, c2.2]
  have hAc := N77_4Cht.col_cont hA.dif.continuousOn hl
  have hZd : ContinuousOn Z (openStrip I.modulus) :=
    continuousOn_const.sub (hF.dif.continuousOn.comp (by fun_prop) fun w hw => flip_mem hw)
  have hZc := N77_4Cht.col_cont hZd hl
  have hmz : mean (fun w => A w - Z w) (I.modulus / 2) = 0 := by
    rw [mean_sub hAc hZc, hA.mean_eq hm hx, hF.mean_flip hm hx, sub_self]
  have hmz' : mean (fun w => Z w - A w) (I.modulus / 2) = 0 := by
    rw [mean_sub hZc hAc, hA.mean_eq hm hx, hF.mean_flip hm hx, sub_self]
  have u1 := mean_le (c := 1 / 4 - c) (hA.dif.continuousOn.sub hZd) hl fun z hz => by
    have := (abs_le.1 (key z hz)).2; show (A z - Z z).re ≤ _; rw [sub_re]; linarith
  have u2 := mean_le (c := 1 / 4 + c) (hZd.sub hA.dif.continuousOn) hl fun z hz => by
    have := (abs_le.1 (key z hz)).1; show (Z z - A z).re ≤ _; rw [sub_re]; linarith
  have h2π := Real.two_pi_pos
  have u1' : 0 ≤ 1 / 4 - c := by
    have : 0 ≤ 2 * π * (1 / 4 - c) := hmz ▸ u1
    exact nonneg_of_mul_nonneg_right this h2π
  have u2' : 0 ≤ 1 / 4 + c := by
    have : 0 ≤ 2 * π * (1 / 4 + c) := hmz' ▸ u2
    exact nonneg_of_mul_nonneg_right this h2π
  rw [abs_le]; constructor <;> linarith

end IGBlueprint.Lib.N80_3Fin.Clk
