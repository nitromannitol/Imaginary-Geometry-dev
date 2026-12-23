import IGBlueprint.Lib.N37_4FinBnkAppB
import IGBlueprint.Lib.RadGen
import Mathlib.Analysis.ODE.Gronwall

/-!
# Node 37.4, part `Approach`: comparison of two radial flows

`app_compare`: a trajectory which stays off the driver point is followed by the trajectories of close drivers, in the closed disk. `tip_off`: so the tips
of close drivers do not come to a good point. `gap_off`: the gap of a close driver stays away from `0` and `2π` if the force point is good.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib

/-- `ζ` solves the radial flow of `W` on `[0, s]` in the closed disk. -/
def AppSol (W : Angle) (s : ℝ) (ζ : ℝ → ℂ) : Prop := ∀ r ∈ Icc 0 s, ‖ζ r‖ ≤ 1 ∧
  HasDerivWithinAt ζ (ζ r * radQ (ζ r * cis (-W r.toNNReal))) (Icc 0 s) r

theorem app_off (ζ : ℂ) (a : ℝ) : ‖1 - ζ * cis (-a)‖ = ‖ζ - cis a‖ := by
  have hc : cis (-a) * cis a = 1 := by unfold cis; rw [← Complex.exp_add]; push_cast; simp
  have e : 1 - ζ * cis (-a) = - cis (-a) * (ζ - cis a) := by linear_combination -hc
  rw [e, norm_mul, norm_neg, SW.norm_cis', one_mul]

theorem app_field {ζ₁ ζ₂ c₁ c₂ : ℂ} {a : ℝ} (ha : 0 < a) (h₁ : ‖ζ₁‖ ≤ 1) (h₂ : ‖ζ₂‖ ≤ 1) (h₃ : a ≤ ‖1 - ζ₁ * c₁‖) (h₄ : a ≤ ‖1 - ζ₂ * c₂‖) :
    ‖ζ₁ * radQ (ζ₁ * c₁) - ζ₂ * radQ (ζ₂ * c₂)‖ ≤ (1 + 2 / a ^ 2) * (‖ζ₁ - ζ₂‖ + ‖c₁ - c₂‖) := by
  have h5 : 1 - ζ₁ * c₁ ≠ 0 := norm_pos_iff.1 (ha.trans_le h₃)
  have h6 : 1 - ζ₂ * c₂ ≠ 0 := norm_pos_iff.1 (ha.trans_le h₄)
  have e : ζ₁ * radQ (ζ₁ * c₁) - ζ₂ * radQ (ζ₂ * c₂) =
      2 * ((ζ₁ - ζ₂) + ζ₁ * ζ₂ * (c₁ - c₂)) / ((1 - ζ₁ * c₁) * (1 - ζ₂ * c₂)) - (ζ₁ - ζ₂) := by
    unfold radQ; field_simp; ring
  have h7 : ‖(ζ₁ - ζ₂) + ζ₁ * ζ₂ * (c₁ - c₂)‖ ≤ ‖ζ₁ - ζ₂‖ + ‖c₁ - c₂‖ := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_mul h₁ h₂ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have h8 : ‖2 * ((ζ₁ - ζ₂) + ζ₁ * ζ₂ * (c₁ - c₂)) / ((1 - ζ₁ * c₁) * (1 - ζ₂ * c₂))‖ ≤ 2 * (‖ζ₁ - ζ₂‖ + ‖c₁ - c₂‖) / a ^ 2 := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_two, sq]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h7 zero_le_two) (by positivity)
      (mul_le_mul h₃ h₄ ha.le (norm_nonneg _))
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have : (1 + 2 / a ^ 2) * (‖ζ₁ - ζ₂‖ + ‖c₁ - c₂‖) = 2 * (‖ζ₁ - ζ₂‖ + ‖c₁ - c₂‖) / a ^ 2 + (‖ζ₁ - ζ₂‖ + ‖c₁ - c₂‖) := by ring
  rw [this]
  linarith [norm_nonneg (c₁ - c₂)]

/-- The Lipschitz constant and the smallness condition. -/
def appL (d : ℝ) : ℝ := 1 + 2 / (d / 2) ^ 2

def AppSmall (d ε T : ℝ) : Prop := 0 < ε ∧ 2 * ε * Real.exp (2 * appL d * T) ≤ d / 4

theorem appL_pos (d : ℝ) : 0 < appL d := by unfold appL; positivity

theorem exists_small {d : ℝ} (hd : 0 < d) (T : ℝ) : ∃ ε, AppSmall d ε T := by
  refine ⟨d / 8 * Real.exp (-(2 * appL d * T)), by positivity, le_of_eq ?_⟩
  rw [Real.exp_neg]
  have := (Real.exp_pos (2 * appL d * T)).ne'
  field_simp; ring

variable {U W : Angle} {d ε T : ℝ}

/-- **Comparison.** -/
theorem app_compare (hd : 0 < d) (hε : AppSmall d ε T) {s : ℝ} (hsT : s ≤ T) {ζ₁ ζ₂ : ℝ → ℂ} (h₁ : AppSol U s ζ₁)
    (h₂ : AppSol W s ζ₂) (hl : ∀ t ∈ Icc 0 s, d ≤ ‖ζ₁ t - cis (U t.toNNReal)‖) (hUW : ∀ t ∈ Icc 0 s, |U t.toNNReal - W t.toNNReal| ≤ ε)
    (h0 : ‖ζ₁ 0 - ζ₂ 0‖ ≤ ε) {t : ℝ} (ht : t ∈ Icc 0 s) : ‖ζ₁ t - ζ₂ t‖ ≤ d / 4 ∧ d / 2 ≤ ‖ζ₂ t - cis (W t.toNNReal)‖ := by
  obtain ⟨hε0, hεd⟩ := hε
  have hL := appL_pos d
  have hBle : ∀ r ≤ s, 2 * ε * Real.exp (2 * appL d * r) ≤ d / 4 := fun r hr => by
    refine le_trans ?_ hεd
    have : Real.exp (2 * appL d * r) ≤ Real.exp (2 * appL d * T) := Real.exp_le_exp.2 (by nlinarith)
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hBge : ∀ r, 0 ≤ r → 2 * ε ≤ 2 * ε * Real.exp (2 * appL d * r) := fun r hr => by
    have : 1 ≤ Real.exp (2 * appL d * r) := Real.one_le_exp (by positivity)
    nlinarith
  have hfar : ∀ r ∈ Icc 0 s, ‖ζ₁ r - ζ₂ r‖ ≤ d / 4 → d / 2 ≤ ‖ζ₂ r - cis (W r.toNNReal)‖ := fun r hr h => by
    have h3 : ‖cis (U r.toNNReal) - cis (W r.toNNReal)‖ ≤ d / 4 := (N42_1Fin.norm_cis_sub_le _ _).trans ((hUW r hr).trans (by
      have := hBge r hr.1; have := hBle r hr.2; linarith))
    have h4 := hl r hr
    have h5 : ζ₁ r - cis (U r.toNNReal) = (ζ₁ r - ζ₂ r) + (ζ₂ r - cis (W r.toNNReal)) - (cis (U r.toNNReal) - cis (W r.toNNReal)) := by ring
    rw [h5] at h4
    have h6 := norm_sub_le ((ζ₁ r - ζ₂ r) + (ζ₂ r - cis (W r.toNNReal))) (cis (U r.toNNReal) - cis (W r.toNNReal))
    have h7 := norm_add_le (ζ₁ r - ζ₂ r) (ζ₂ r - cis (W r.toNNReal))
    linarith
  have key := image_norm_le_of_norm_deriv_right_lt_deriv_boundary (a := 0) (b := s) (f := fun r => ζ₁ r - ζ₂ r)
    (f' := fun r => ζ₁ r * radQ (ζ₁ r * cis (-U r.toNNReal)) - ζ₂ r * radQ (ζ₂ r * cis (-W r.toNNReal)))
    (B := fun r => 2 * ε * Real.exp (2 * appL d * r)) (B' := fun r => 2 * ε * (Real.exp (2 * appL d * r) * (2 * appL d)))
    (fun r hr => ((h₁ r hr).2.sub (h₂ r hr).2).continuousWithinAt)
    (fun r hr => ((h₁ r (Ico_subset_Icc_self hr)).2.sub (h₂ r (Ico_subset_Icc_self hr)).2).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hr))
    (by simp only [mul_zero, Real.exp_zero, mul_one]; linarith)
    (fun r => by
      have := ((hasDerivAt_id r).const_mul (2 * appL d)).exp.const_mul (2 * ε)
      simpa using this)
    (fun r hr he => by
      have hr' := Ico_subset_Icc_self hr
      have hle : ‖ζ₁ r - ζ₂ r‖ ≤ d / 4 := he.le.trans (hBle r hr.2.le)
      have h3 : d / 2 ≤ ‖1 - ζ₁ r * cis (-U r.toNNReal)‖ := by rw [app_off]; linarith [hl r hr']
      have h4 : d / 2 ≤ ‖1 - ζ₂ r * cis (-W r.toNNReal)‖ := by rw [app_off]; exact hfar r hr' hle
      have h5 := app_field (half_pos hd) (h₁ r hr').1 (h₂ r hr').1 h3 h4
      have h6 : ‖cis (-U r.toNNReal) - cis (-W r.toNNReal)‖ ≤ ε := by
        refine (N42_1Fin.norm_cis_sub_le _ _).trans (le_trans (le_of_eq ?_) (hUW r hr'))
        rw [← abs_neg]; congr 1; ring
      have he' : ‖ζ₁ r - ζ₂ r‖ = 2 * ε * Real.exp (2 * appL d * r) := he
      refine h5.trans_lt ?_
      show appL d * _ < _
      have h7 := hBge r hr.1
      rw [he']
      nlinarith [mul_pos hε0 (Real.exp_pos (2 * appL d * r)), mul_pos hL (mul_pos hε0 (Real.exp_pos (2 * appL d * r)))])
  have h8 : ‖ζ₁ t - ζ₂ t‖ ≤ d / 4 := (key ht).trans (hBle t ht.2)
  exact ⟨h8, hfar t ht h8⟩

theorem AppSol.of_disk {T : ℝ≥0} {y : ℂ} {ζ : ℝ → ℂ} (h : DiskSol W T y ζ) {s : ℝ} (hs : s ≤ T) : AppSol W s ζ := fun r hr => by
  have hsub : Icc 0 s ⊆ Icc 0 (T : ℝ) := Icc_subset_Icc_right hs
  have h1 := h.2.1 (hsub hr)
  simp only [D, mem_ball_zero_iff] at h1
  exact ⟨h1.le, (h.2.2 r (hsub hr)).mono hsub⟩

/-- **The tip of a close driver does not come to a good point.** -/
theorem tip_off {T : ℝ≥0} (hd : 0 < d) (hε : AppSmall d ε T) (hUW : ∀ t ≤ T, |U t - W t| ≤ ε) {z : ℂ}
    (hz : ∀ᶠ y in 𝓝[D] z, AppGood U T d y) {t : ℝ≥0} (ht : t ≤ T) (hg : diskGenerated W t) : radialTip W t ≠ z := by
  intro he
  obtain ⟨hc, -, hb, hi, -, -⟩ := hg
  have hcl : cis (W t) ∈ closure D := RadSew.mem_closure_D_cis _
  have h1 : Tendsto (radialInv W t) (𝓝[D] (cis (W t))) (𝓝[D] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨he ▸ (hc _ hcl).mono_left (nhdsWithin_mono _ subset_closure), ?_⟩
    exact eventually_nhdsWithin_of_forall fun v hv => RadSew.radialDomain_subset_D (hb.mapsTo hv)
  have h2 : ∀ᶠ v in 𝓝[D] (cis (W t)), dist v (cis (W t)) < d / 2 := nhdsWithin_le_nhds (ball_mem_nhds _ (half_pos hd))
  have : (𝓝[D] (cis (W t))).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  obtain ⟨v, ⟨⟨ζ, hζ, hl⟩, h3⟩, hv⟩ := (((h1.eventually hz).and h2).and self_mem_nhdsWithin).exists
  obtain ⟨ξ, hξ⟩ := hb.mapsTo hv
  have ht' : (t : ℝ) ≤ T := ht
  have h4 := app_compare hd hε ht' (AppSol.of_disk hζ ht') (AppSol.of_disk hξ le_rfl) (fun r hr => hl r ⟨hr.1, hr.2.trans ht'⟩)
    (fun r hr => hUW _ (Real.toNNReal_le_iff_le_coe.2 (hr.2.trans ht'))) (by rw [hζ.1, hξ.1, sub_self, norm_zero]; exact hε.1.le)
    (t := t) ⟨t.2, le_rfl⟩
  have h5 : ξ t = v := by rw [← radialMap_eq hξ]; exact hi.1 hv
  rw [h5, Real.toNNReal_coe] at h4
  rw [dist_eq_norm] at h3
  linarith [h4.2]

/-- **The gap of a close driver.** -/
theorem gap_off {T : ℝ≥0} (hd : 0 < d) (hε : AppSmall d ε T) {v : ℝ} (hv : ∀ᶠ y in 𝓝[D] (cis v), AppGood U T d y) {X : Angle} (hX : Continuous X)
    {s : ℝ≥0} (hs : s ≤ T) (hXs : ∀ t ≤ s, X t ∈ Ioo 0 (2 * π)) (hUW : ∀ t ≤ s, |U t - (v + cotInt X t - X t)| ≤ ε) :
    X s ∈ Icc (d / 2) (2 * π - d / 2) := by
  have : (𝓝[D] (cis v)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (RadSew.mem_closure_D_cis _)
  obtain ⟨y, ⟨ζ, hζ, hl⟩, h1⟩ := (hv.and (nhdsWithin_le_nhds (ball_mem_nhds (cis v) hε.1))).exists
  have hs' : (s : ℝ) ≤ T := hs
  have hin : ∀ r ∈ Icc (0 : ℝ) s, X r.toNNReal ∈ Ioo 0 (2 * π) := fun r hr => hXs _ (Real.toNNReal_le_iff_le_coe.2 hr.2)
  have hsin : ∀ x ∈ Ioo 0 (2 * π), 0 < Real.sin (x / 2) := fun x hx => Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
  have hcot : ContinuousOn (fun r : ℝ => Real.cot (X r.toNNReal / 2)) (Icc 0 s) := by
    have hX' : Continuous fun r : ℝ => X r.toNNReal / 2 := (hX.comp continuous_real_toNNReal).div_const 2
    simp only [Real.cot_eq_cos_div_sin]
    exact (Real.continuous_cos.comp hX').continuousOn.div (Real.continuous_sin.comp hX').continuousOn fun r hr => (hsin _ (hin r hr)).ne'
  have hsol : AppSol (fun t => v + cotInt X t - X t) s (fun r => cis (v + ∫ u in (0 : ℝ)..r, Real.cot (X u.toNNReal / 2))) := fun r hr => by
    refine ⟨(SW.norm_cis' _).le, ?_⟩
    have h2 : HasDerivWithinAt (fun r => v + ∫ u in (0 : ℝ)..r, Real.cot (X u.toNNReal / 2)) (Real.cot (X r.toNNReal / 2)) (Icc 0 s) r :=
      (QuantumZipper.FwdClock.hasDerivWithinAt_integral_Icc hcot hr).const_add v
    have h3 := (h2.ofReal_comp.mul_const Complex.I).cexp
    refine h3.congr_deriv ?_
    have hr0 : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr.1
    set V := v + ∫ u in (0 : ℝ)..r, Real.cot (X u.toNNReal / 2) with hV
    have e1 : cis V * cis (-(v + cotInt X r.toNNReal - X r.toNNReal)) = cis (X r.toNNReal) := by
      unfold cis cotInt; rw [hr0, ← Complex.exp_add]; congr 1; rw [hV]; push_cast; ring
    have hS := (hsin _ (hin r hr)).ne'
    have e2 : radQ (cis (X r.toNNReal)) = Complex.I * (Real.cot (X r.toNNReal / 2) : ℂ) := by
      rw [radQ_cis hS]
    show _ = cis V * radQ (cis V * _)
    rw [e1, e2]; unfold cis; ring
  have h4 := app_compare hd hε hs' (AppSol.of_disk hζ hs') hsol (fun r hr => hl r ⟨hr.1, hr.2.trans hs'⟩)
    (fun r hr => hUW _ (Real.toNNReal_le_iff_le_coe.2 hr.2)) (by
      rw [hζ.1, intervalIntegral.integral_same, add_zero, ← dist_eq_norm]; exact (mem_ball.1 h1).le) (t := s) ⟨s.2, le_rfl⟩
  have h5 := h4.2
  have hXm := hXs s le_rfl
  have e3 : v + (∫ u in (0 : ℝ)..(s : ℝ), Real.cot (X u.toNNReal / 2)) - (v + cotInt X s - X s) = X s := by unfold cotInt; ring
  rw [Real.toNNReal_coe, ← dist_eq_norm, N56_4Fin.cis_dist, e3, abs_of_pos (hsin _ hXm)] at h5
  have h6 : Real.sin (X s / 2) ≤ X s / 2 := Real.sin_le (by linarith [hXm.1])
  have h7 : Real.sin (X s / 2) ≤ π - X s / 2 := by rw [← Real.sin_pi_sub]; exact Real.sin_le (by linarith [hXm.2])
  exact ⟨by linarith, by linarith⟩

end IGBlueprint.Lib.N37_4Fin
