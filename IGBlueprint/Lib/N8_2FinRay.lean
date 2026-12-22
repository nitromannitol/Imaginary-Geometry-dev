import IGBlueprint.Lib.N8_2FinEnt

/-!
# Node 8.2: entrance from two nearly merged marks, conclusion

`phi_ray_tendsto` and `phi_axis_tendsto`: the mean of a Lipschitz functional of the driver from the
states `ρ j • y` (`y` interior) and `(e j, 0)` tends to its mean from two adjacent seeds.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint IGBlueprint.Lib.StageMarkov InteractingSLE.LawUnique IGBlueprint.Lib.N2_1

variable {K α β : ℝ} {y : ℝ × ℝ} {F G : Pth → ℝ} {S S' : ℝ≥0} {C L C' L' : ℝ}

theorem phi_add (hK : 0 < K) (hF : LipF F S C L) (hG : LipF G S' C' L') (h1 : 0 ≤ y.1)
    (h2 : 0 ≤ y.2) : phi K α β (fun x => F x + G x) y = phi K α β F y + phi K α β G y := by
  haveI := isProb_drv hK (ordered_U (α := α) (β := β) h1 h2)
  exact integral_add (Integrable.of_bound hF.meas.aestronglyMeasurable C (ae_of_all _ hF.bdd))
    (Integrable.of_bound hG.meas.aestronglyMeasurable C' (ae_of_all _ hG.bdd))

/-- **Entrance along an interior ray.** -/
theorem phi_ray_tendsto (hK : ordinary K) (h81 : StageJoin K) (hα : -2 < α) (hβ : -2 < β)
    (hF : LipF F S C L) (h1 : 0 < y.1) (h2 : 0 < y.2) {ρ : ℕ → ℝ} (hρ0 : ∀ n, 0 < ρ n)
    (hρ : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun n => phi K α β F (ρ n * y.1, ρ n * y.2)) atTop (𝓝 (phi K α β F (0, 0))) := by
  by_contra hcon
  rw [Metric.tendsto_atTop] at hcon
  push Not at hcon
  obtain ⟨δ, hδ, hcon⟩ := hcon
  obtain ⟨ns, hns, hbad⟩ := extraction_of_frequently_atTop
    (P := fun n => δ ≤ dist (phi K α β F (ρ n * y.1, ρ n * y.2)) (phi K α β F (0, 0)))
    (frequently_atTop.2 hcon)
  set ρ' : ℕ → ℝ := fun n => ρ (ns n) with hρ'
  have hρ0' : ∀ n, 0 < ρ' n := fun n => hρ0 _
  have hρt : Tendsto ρ' atTop (𝓝 0) := hρ.comp hns.tendsto_atTop
  have hC := hF.C_nonneg
  have hL := hF.nn
  set η : ℝ := δ / (2 * C + 3 * L + 1) with hη
  have hden : 0 < 2 * C + 3 * L + 1 := by positivity
  have hη0 : 0 < η := by positivity
  obtain ⟨h, hh0, hh1, hA0, hB0⟩ := phi_small hK hα hβ (3 * S) (half_pos hη0)
  have hAl : LipF (oA (3 * S) h) (3 * S) 1 1 := lipF_oA (by
    rw [abs_of_nonneg h.coe_nonneg]; exact_mod_cast hh1)
  have hBl : LipF (oB (3 * S) h) (3 * S + h) 1 2 := lipF_oB
  have hG := hAl.add hBl
  set r : ℕ → ℝ := fun m => min (min y.1 y.2) (1 / ((m : ℝ) + 1)) with hr
  have hr0 : ∀ m, 0 < r m := fun m => lt_min (lt_min h1 h2) (by positivity)
  choose z j hz hzF hzG using fun m => exists_typical hK hα hβ hF hG hρ0' hρt h1 h2 (hr0 m) hη0
  have hz12 : ∀ m, 0 < (z m).1 ∧ 0 < (z m).2 := fun m => by
    have h3 := hz m
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at h3
    have h4 : r m ≤ y.1 := (min_le_left _ _).trans (min_le_left _ _)
    have h5 : r m ≤ y.2 := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨by linarith [(abs_lt.1 h3.1).1], by linarith [(abs_lt.1 h3.2).1]⟩
  have hzt : Tendsto z atTop (𝓝 y) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun m => dist_nonneg) (fun m => ((hz m).le.trans (min_le_right _ _)))
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨hm, has⟩ := moving_U (K := K) hα hβ h1 h2 (fun n => (hz12 n).1) (fun n => (hz12 n).2) hzt
  obtain ⟨J, ε, hJ, hε, hprob⟩ := h81 _ _ hm has
  have hε0 : 0 < min (1 / 2 : ℝ) (min (h / 2) (h / (3 * (S + 1)))) := by
    have : (0 : ℝ) < h := hh0
    positivity
  have hp0 : ∀ᶠ m in atTop, (J m) {p | ¬ Align (ε m) p.1 p.2} < ENNReal.ofReal η :=
    hprob.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hη0))
  obtain ⟨m, hm1, hm2⟩ := ((hε.eventually (gt_mem_nhds hε0)).and hp0).exists
  have hS0 : (0 : ℝ) ≤ S := S.coe_nonneg
  have e1 : ε m ≤ 1 / 2 := hm1.le.trans (min_le_left _ _)
  have e2 : 2 * ε m ≤ h := by
    have := hm1.le.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have e3 : 3 * ε m * S ≤ h := by
    have h3 := hm1.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h3
    rcases le_or_gt 0 (ε m) with h4 | h4
    · nlinarith
    · have : (0 : ℝ) ≤ h := h.coe_nonneg
      nlinarith
  have hcmp := compare_join hK hα hβ hF h1.le h2.le (hz12 m).1.le (hz12 m).2.le
    (hρ0' (j m)) (hJ m) e1 e2 e3 hh1
  have hJr : (J m).real {p | ¬ Align (ε m) p.1 p.2} ≤ η :=
    ENNReal.toReal_le_of_le_ofReal hη0.le hm2.le
  have hpa : phi K α β (fun x => oA (3 * S) h x + oB (3 * S) h x) (ρ' (j m) * (z m).1,
      ρ' (j m) * (z m).2) = phi K α β (oA (3 * S) h) (ρ' (j m) * (z m).1, ρ' (j m) * (z m).2) +
      phi K α β (oB (3 * S) h) (ρ' (j m) * (z m).1, ρ' (j m) * (z m).2) :=
    phi_add hK.1 hAl hBl (mul_pos (hρ0' _) (hz12 m).1).le (mul_pos (hρ0' _) (hz12 m).2).le
  have hp0' : phi K α β (fun x => oA (3 * S) h x + oB (3 * S) h x) (0, 0) =
      phi K α β (oA (3 * S) h) (0, 0) + phi K α β (oB (3 * S) h) (0, 0) :=
    phi_add hK.1 hAl hBl le_rfl le_rfl
  have hGm := hzG m
  rw [hpa, hp0'] at hGm
  have hG3 : phi K α β (oA (3 * S) h) (ρ' (j m) * (z m).1, ρ' (j m) * (z m).2) +
      phi K α β (oB (3 * S) h) (ρ' (j m) * (z m).1, ρ' (j m) * (z m).2) ≤ 3 * η := by
    linarith [(abs_lt.1 hGm).2]
  have hb := hbad (j m)
  rw [Real.dist_eq] at hb
  have htri := abs_sub_le (phi K α β F (ρ' (j m) * y.1, ρ' (j m) * y.2))
    (phi K α β F (ρ' (j m) * (z m).1, ρ' (j m) * (z m).2)) (phi K α β F (0, 0))
  have h6 : 2 * C * (J m).real {p | ¬ Align (ε m) p.1 p.2} ≤ 2 * C * η :=
    mul_le_mul_of_nonneg_left hJr (by positivity)
  have h7 := mul_le_mul_of_nonneg_left hG3 hL
  have h8 : δ = (2 * C + 3 * L + 1) * η := by rw [hη]; field_simp
  have h9 := hzF m
  have hfin : δ < δ := by
    calc δ ≤ _ := hb
      _ ≤ _ := htri
      _ < (2 * C * η + L * (3 * η)) + η := by linarith
      _ = δ := by rw [h8]; ring
  exact lt_irrefl _ hfin

/-- The mean of the restarted driver at scale `ρ`. -/
theorem mean_restart (hK : ordinary K) (hα : -2 < α) (hβ : -2 < β) (hF : LipF F S C L)
    (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2) {ρ : ℝ} (hρ : 0 < ρ) {q : ℝ≥0} (hq : 0 < q) :
    ∫ a, F (sW ((tf ρ)⁻¹ * q) (N61_1.sdil (tf ρ) a)) ∂stageLaw K (U α β y) =
      ∫ a, phi K α β F (ρ * (stt q a).1, ρ * (stt q a).2) ∂stageLaw K (U α β y) := by
  have h0 : 0 < (tf ρ)⁻¹ * q := mul_pos (inv_pos.2 (pos_iff_ne_zero.2 (tf_ne hρ))) hq
  have h1' := mul_nonneg hρ.le h1
  have h2' := mul_nonneg hρ.le h2
  have hsm := N61_1.measurable_sdil (tf_ne hρ)
  have h := setIntegral_shf (y := (ρ * y.1, ρ * y.2)) hK hα hβ h1' h2' h0 hF.meas hF.bdd
    (B := univ) (show PastMeasurable _ _ _ from MeasurableSet.univ)
  have hφ := aesm_phi (y := (ρ * y.1, ρ * y.2)) hK.1 hα hβ h1' h2' h0 hF.meas
  simp only [Measure.restrict_univ] at h
  rw [← map_sdil_tf (α := α) (β := β) hK.1 h1 h2 hρ] at h hφ
  rw [imap hsm (f := fun a => F (sW ((tf ρ)⁻¹ * q) a)) (hF.meas.comp (measurable_sW _)),
    integral_map hsm.aemeasurable hφ] at h
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  have e : tf ρ * ((tf ρ)⁻¹ * q) = q := mul_inv_cancel_left₀ (tf_ne hρ) q
  show phi K α β F (stt ((tf ρ)⁻¹ * q) (N61_1.sdil (tf ρ) a)) = _
  rw [stt_tf hρ, e]

/-- **Entrance along the axis.** -/
theorem phi_axis_tendsto (hK : ordinary K) (h81 : StageJoin K) (hα : -2 < α) (hβ : -2 < β)
    (hF : LipF F S C L) {e : ℕ → ℝ} (he0 : ∀ n, 0 < e n) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => phi K α β F (e n, 0)) atTop (𝓝 (phi K α β F (0, 0))) := by
  obtain ⟨c, hc, hin⟩ := exists_time_inner (K := K) (α := α) (β := β) hK hα hβ
  have hl : (U α β (1, 0)).legal := legal_U hα hβ zero_le_one le_rfl
  haveI := isProb_stage hK.1 hl.1
  set P := stageLaw K (U α β (1, 0)) with hP
  set τ : ℕ → ℝ≥0 := fun n => (tf (e n))⁻¹ * c with hτ
  have hτt : Tendsto τ atTop (𝓝 0) := by
    have h1 : ∀ n, (τ n : ℝ) = e n ^ 2 * c := fun n => by
      have := he0 n
      simp only [hτ]
      rw [NNReal.coe_mul, NNReal.coe_inv, tf, Real.coe_toNNReal _ (by positivity), inv_pow, inv_inv]
    rw [← NNReal.tendsto_coe]
    simp only [h1]
    simpa using (he.pow 2).mul_const (c : ℝ)
  -- limits of the restarted means
  have key : ∀ {H : Pth → ℝ} {S C L}, LipF H S C L → Tendsto (fun n =>
      ∫ a, H (sW (τ n) (N61_1.sdil (tf (e n)) a)) ∂P) atTop (𝓝 (phi K α β H (0, 0))) := by
    intro H S C L hH
    have h := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun n a => phi K α β H (e n * (stt c a).1, e n * (stt c a).2))
      (f := fun _ => phi K α β H (0, 0)) (fun _ => C)
      (fun n => aesm_scaled hK hα hβ hH.meas zero_le_one le_rfl (he0 n) hc) (integrable_const _)
      (fun n => by
        filter_upwards [hin] with a ha
        exact abs_phi_le hK.1 hH.bdd (mul_pos (he0 n) ha.1).le (mul_pos (he0 n) ha.2).le)
      (by filter_upwards [hin] with a ha using phi_ray_tendsto hK h81 hα hβ hH ha.1 ha.2 he0 he)
    rw [integral_const, probReal_univ, one_smul] at h
    exact h.congr fun n => (mean_restart hK hα hβ hH zero_le_one le_rfl (he0 n) hc).symm
  -- the early part of the path is small
  have hearly : Tendsto (fun n => ∫ a, oA c (e n) a.W ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun n a => oA c (e n) a.W) (f := fun _ => 0) (fun _ => 1)
      (fun n => (measurable_oA.comp measurable_drvOf).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun a => by
        rw [Real.norm_eq_abs, abs_of_nonneg oA_nonneg]; exact oA_le_one)
      (by filter_upwards [ae_cont hK hl] with a ha using oA_tendsto ha.1 he)
    simpa using this
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hL := hF.nn
  set η := ε / (4 * (L + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨h, hh0, hh1, -, hB0⟩ := phi_small hK hα hβ S hη0
  have ev1 := (Metric.tendsto_atTop.1 (key hF) (ε / 4) (by positivity))
  have ev2 : ∀ᶠ n in atTop, ∫ a, oB S h (sW (τ n) (N61_1.sdil (tf (e n)) a)) ∂P < η :=
    (key (lipF_oB (T := S) (h := h))).eventually (gt_mem_nhds hB0)
  have ev3 : ∀ᶠ n in atTop, ∫ a, oA c (e n) a.W ∂P < η := hearly.eventually (gt_mem_nhds hη0)
  have ev4 : ∀ᶠ n in atTop, τ n ≤ h := hτt.eventually (eventually_le_nhds hh0)
  obtain ⟨N₁, hN₁⟩ := ev1
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (ev2.and (ev3.and ev4))
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have g1 := hN₁ n ((le_max_left _ _).trans hn)
  obtain ⟨g2, g3, g4⟩ := hN₂ n ((le_max_right _ _).trans hn)
  have hs := N61_1.measurable_sdil (tf_ne (he0 n))
  have e0 : phi K α β F (e n, 0) = ∫ a, F (N61_1.sdil (tf (e n)) a).W ∂P := by
    have := phi_scaled (α := α) (β := β) (y := (1, 0)) hK.1 hF.meas zero_le_one le_rfl (he0 n)
    simpa only [mul_one, mul_zero] using this
  have hi1 : Integrable (fun a => F (N61_1.sdil (tf (e n)) a).W) P :=
    Integrable.of_bound (hF.meas.comp (measurable_drvOf.comp hs)).aestronglyMeasurable C
      (ae_of_all _ fun a => hF.bdd _)
  have hi2 : Integrable (fun a => F (sW (τ n) (N61_1.sdil (tf (e n)) a))) P :=
    Integrable.of_bound (hF.meas.comp ((measurable_sW _).comp hs)).aestronglyMeasurable C
      (ae_of_all _ fun a => hF.bdd _)
  have hi3 : Integrable (fun a => oB S h (sW (τ n) (N61_1.sdil (tf (e n)) a))) P :=
    Integrable.of_bound (measurable_oB.comp ((measurable_sW _).comp hs)).aestronglyMeasurable 1
      (ae_of_all _ fun a => by rw [Real.norm_eq_abs, abs_of_nonneg oB_nonneg]; exact oB_le_one)
  have hi4 : Integrable (fun a : Stage => oA c (e n) a.W) P :=
    Integrable.of_bound (measurable_oA.comp measurable_drvOf).aestronglyMeasurable 1
      (ae_of_all _ fun a => by rw [Real.norm_eq_abs, abs_of_nonneg oA_nonneg]; exact oA_le_one)
  have hdiff : |∫ a, F (N61_1.sdil (tf (e n)) a).W ∂P -
      ∫ a, F (sW (τ n) (N61_1.sdil (tf (e n)) a)) ∂P| ≤ L * (η + η) := by
    rw [← integral_sub hi1 hi2]
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono_ae (hi1.sub hi2).abs ((hi3.add hi4).const_mul L) ?_).trans ?_
    · filter_upwards [ae_cont hK hl] with a ha
      set x := (N61_1.sdil (tf (e n)) a).W with hx
      have hxc : Continuous x := continuous_sdil_W ha.1
      have hx0 : x 0 = 0 := by
        show (√(tf (e n) : ℝ))⁻¹ * a.W (tf (e n) * 0) = 0
        rw [mul_zero, ha.2, mul_zero]
      have hsc : Continuous (shf (τ n) x) :=
        (hxc.comp (continuous_const.add continuous_id)).sub continuous_const
      show |F x - F (shf (τ n) x)| ≤ L * (oB S h (shf (τ n) x) + oA c (e n) a.W)
      rw [abs_sub_comm]
      refine (hF.lip _ _ hsc hxc).trans (mul_le_mul_of_nonneg_left ?_ hL)
      refine (dS_restart' hxc hx0 g4).trans (add_le_add le_rfl ?_)
      refine oA_le fun u hu => ?_
      have hu' : tf (e n) * u ≤ c := by
        calc tf (e n) * u ≤ tf (e n) * τ n := mul_le_mul_of_nonneg_left hu zero_le
          _ = c := mul_inv_cancel_left₀ (tf_ne (he0 n)) c
      have h3 := le_oA (h := e n) ha.1 hu'
      have h4 : x u = e n * a.W (tf (e n) * u) := by
        show (√(tf (e n) : ℝ))⁻¹ * a.W (tf (e n) * u) = _
        rw [sqrt_tf (he0 n)]
      rw [one_mul, h4]
      exact h3
    · rw [integral_const_mul]
      have := integral_add hi3 hi4
      simp only [Pi.add_apply] at this ⊢
      rw [this]
      exact mul_le_mul_of_nonneg_left (add_le_add g2.le g3.le) hL
  rw [Real.dist_eq] at g1 ⊢
  rw [e0]
  have h5 : L * (η + η) ≤ ε / 2 := by
    have : η * (4 * (L + 1)) = ε := by rw [hη]; field_simp
    nlinarith
  calc _ ≤ _ := abs_sub_le _ (∫ a, F (sW (τ n) (N61_1.sdil (tf (e n)) a)) ∂P) _
    _ < ε := by linarith

end IGBlueprint.Lib.N8_2Fin
