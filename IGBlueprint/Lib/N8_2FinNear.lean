import IGBlueprint.Lib.N8_2FinScale
import IGBlueprint.Lib.N8_2FinOsc

/-!
# Node 8.2: Lipschitz functionals seen from small typical states

`near0`: from two adjacent seeds, the mean of a Lipschitz functional seen from the state at a time
`τ n → 0` tends in mean to its mean from the origin. `exists_typical`: hence, for any small scales
`ρ j`, there are states close to a given interior `y` from which, at some scale `ρ j`, the means of
two functionals are close to those from the origin.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint IGBlueprint.Lib.StageMarkov InteractingSLE.LawUnique IGBlueprint.Lib.N2_1

variable {K α β : ℝ} {y : ℝ × ℝ} {F G : Pth → ℝ} {S S' : ℝ≥0} {C L C' L' : ℝ}

theorem ae_cont (hK : ordinary K) {w : Word} (hw : w.legal) :
    ∀ᵐ a ∂stageLaw K w, Continuous a.W ∧ a.W 0 = 0 := by
  filter_upwards [ae_cW hK hw] with a ha
  exact ⟨ha.2.1.1, ha.2.2.2.1⟩

theorem LipF.C_nonneg (hF : LipF F S C L) : 0 ≤ C := (abs_nonneg _).trans (hF.bdd fun _ => 0)

theorem near0_anti (hK : ordinary K) (hα : -2 < α) (hβ : -2 < β) (hF : LipF F S C L)
    {τ : ℕ → ℝ≥0} (hτ0 : ∀ n, 0 < τ n) (hanti : Antitone τ) (hτ : Tendsto τ atTop (𝓝 0)) :
    Tendsto (fun n => ∫ a, |phi K α β F (stt (τ n) a) - phi K α β F (0, 0)|
      ∂stageLaw K (U α β (0, 0))) atTop (𝓝 0) := by
  refine phi_state_tendsto hK hα hβ hτ0 hanti hτ hF.meas hF.bdd ?_
  have hl : (U α β (0, 0)).legal := legal_U hα hβ le_rfl le_rfl
  haveI := isProb_stage hK.1 hl.1
  have h := tendsto_integral_of_dominated_convergence (μ := stageLaw K (U α β (0, 0)))
    (F := fun n a => |F (sW (τ n) a) - F a.W|) (f := fun _ => 0) (fun _ => C + C)
    (fun n => ((hF.meas.comp (measurable_sW _)).sub
      (hF.meas.comp measurable_drvOf)).abs.aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun a => by
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add (hF.bdd _) (hF.bdd _)))
    (by
      filter_upwards [ae_cont hK hl] with a ha
      have h1 : Tendsto (fun n => L * (2 * oB S (τ n) a.W)) atTop (𝓝 0) := by
        simpa using ((oB_tendsto ha.1 hτ).const_mul 2).const_mul L
      refine squeeze_zero (fun n => abs_nonneg _) (fun n => ?_) h1
      refine (hF.lip _ _ ?_ ha.1).trans (mul_le_mul_of_nonneg_left
        (dS_restart ha.1 ha.2 le_rfl) hF.nn)
      exact (ha.1.comp (continuous_const.add continuous_id)).sub continuous_const)
  simpa using h

theorem near0 (hK : ordinary K) (hα : -2 < α) (hβ : -2 < β) (hF : LipF F S C L)
    {τ : ℕ → ℝ≥0} (hτ0 : ∀ n, 0 < τ n) (hτ : Tendsto τ atTop (𝓝 0)) :
    Tendsto (fun n => ∫ a, |phi K α β F (stt (τ n) a) - phi K α β F (0, 0)|
      ∂stageLaw K (U α β (0, 0))) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have h1 : Tendsto (fun n => (τ (ns n))⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
      ⟨hτ.comp hns, Eventually.of_forall fun n => hτ0 _⟩)
  obtain ⟨ms, hms, hms'⟩ := strictMono_subseq_of_tendsto_atTop h1
  refine ⟨ms, near0_anti hK hα hβ hF (τ := fun n => τ (ns (ms n))) (fun n => hτ0 _)
    (fun n k hnk => ?_) (hτ.comp (hns.comp hms.tendsto_atTop))⟩
  exact (inv_le_inv₀ (hτ0 _) (hτ0 _)).1 (hms'.monotone hnk)

/-- `phi` at scale `ρ`, seen from the state at a fixed time. -/
theorem near0_scaled (hK : ordinary K) (hα : -2 < α) (hβ : -2 < β) (hF : LipF F S C L)
    {ρ : ℕ → ℝ} (hρ0 : ∀ n, 0 < ρ n) (hρ : Tendsto ρ atTop (𝓝 0)) {q : ℝ≥0} (hq : 0 < q) :
    Tendsto (fun n => ∫ a, |phi K α β F (ρ n * (stt q a).1, ρ n * (stt q a).2)
      - phi K α β F (0, 0)| ∂stageLaw K (U α β (0, 0))) atTop (𝓝 0) := by
  have hl : (U α β (0, 0)).legal := legal_U hα hβ le_rfl le_rfl
  have hτ0 : ∀ n, 0 < (tf (ρ n))⁻¹ * q := fun n =>
    mul_pos (inv_pos.2 (pos_iff_ne_zero.2 (tf_ne (hρ0 n)))) hq
  have hτ : Tendsto (fun n => (tf (ρ n))⁻¹ * q) atTop (𝓝 0) := by
    have h1 : ∀ n, (((tf (ρ n))⁻¹ * q : ℝ≥0) : ℝ) = ρ n ^ 2 * q := fun n => by
      have := hρ0 n
      rw [NNReal.coe_mul, NNReal.coe_inv, tf, Real.coe_toNNReal _ (by positivity), inv_pow, inv_inv]
    rw [← NNReal.tendsto_coe]
    simp only [h1]
    simpa using (hρ.pow 2).mul_const (q : ℝ)
  refine (near0 hK hα hβ hF hτ0 hτ).congr fun n => ?_
  have hm := map_sdil_tf (α := α) (β := β) (y := (0, 0)) hK.1 le_rfl le_rfl (hρ0 n)
  simp only [mul_zero] at hm
  have hsm : AEStronglyMeasurable (fun a => |phi K α β F (stt ((tf (ρ n))⁻¹ * q) a) -
      phi K α β F (0, 0)|) (stageLaw K (U α β (0, 0))) :=
    ((aesm_phi hK.1 hα hβ le_rfl le_rfl (hτ0 n) hF.meas).sub aestronglyMeasurable_const).norm
  conv_lhs => rw [← hm]
  rw [← hm] at hsm
  rw [integral_map (N61_1.measurable_sdil (tf_ne (hρ0 n))).aemeasurable hsm]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  have e : tf (ρ n) * ((tf (ρ n))⁻¹ * q) = q := mul_inv_cancel_left₀ (tf_ne (hρ0 n)) q
  show |phi K α β F (stt ((tf (ρ n))⁻¹ * q) (N61_1.sdil (tf (ρ n)) a)) - _| = _
  rw [stt_tf (hρ0 n), e]

theorem aesm_scaled (hK : ordinary K) (hα : -2 < α) (hβ : -2 < β) (hF : Measurable F)
    (h1 : 0 ≤ y.1) (h2 : 0 ≤ y.2) {ρ : ℝ} (hρ : 0 < ρ) {q : ℝ≥0} (hq : 0 < q) :
    AEStronglyMeasurable (fun a => phi K α β F (ρ * (stt q a).1, ρ * (stt q a).2))
      (stageLaw K (U α β y)) := by
  have h0 : 0 < (tf ρ)⁻¹ * q := mul_pos (inv_pos.2 (pos_iff_ne_zero.2 (tf_ne hρ))) hq
  have hsm := aesm_phi (y := (ρ * y.1, ρ * y.2)) hK.1 hα hβ (mul_nonneg hρ.le h1)
    (mul_nonneg hρ.le h2) h0 hF
  rw [← map_sdil_tf (α := α) (β := β) hK.1 h1 h2 hρ] at hsm
  have := hsm.comp_measurable (N61_1.measurable_sdil (tf_ne hρ))
  refine this.congr (ae_of_all _ fun a => ?_)
  have e : tf ρ * ((tf ρ)⁻¹ * q) = q := mul_inv_cancel_left₀ (tf_ne hρ) q
  show phi K α β F (stt ((tf ρ)⁻¹ * q) (N61_1.sdil (tf ρ) a)) = _
  rw [stt_tf hρ, e]

/-- **Typical states near an interior state.** -/
theorem exists_typical (hK : ordinary K) (hα : -2 < α) (hβ : -2 < β) (hF : LipF F S C L)
    (hG : LipF G S' C' L') {ρ : ℕ → ℝ} (hρ0 : ∀ n, 0 < ρ n) (hρ : Tendsto ρ atTop (𝓝 0))
    (h1 : 0 < y.1) (h2 : 0 < y.2) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ (z : ℝ × ℝ) (j : ℕ), dist z y < r ∧
      |phi K α β F (ρ j * z.1, ρ j * z.2) - phi K α β F (0, 0)| < δ ∧
      |phi K α β G (ρ j * z.1, ρ j * z.2) - phi K α β G (0, 0)| < δ := by
  have hl : (U α β (0, 0)).legal := legal_U hα hβ le_rfl le_rfl
  haveI := isProb_stage hK.1 hl.1
  obtain ⟨q, hq, hp⟩ := exists_time_near hK hα hβ h1 h2 hr
  set P := stageLaw K (U α β (0, 0)) with hP
  have hsum := (near0_scaled hK hα hβ hF hρ0 hρ hq).add (near0_scaled hK hα hβ hG hρ0 hρ hq)
  rw [add_zero] at hsum
  set p := P.real {a | dist (stt q a) y < r} with hpd
  have hp' : 0 < p := ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  obtain ⟨j, hj⟩ := (hsum.eventually (gt_mem_nhds (mul_pos hδ hp'))).exists
  have hi : ∀ {H : Pth → ℝ} {S C L}, LipF H S C L → Integrable (fun a =>
      |phi K α β H (ρ j * (stt q a).1, ρ j * (stt q a).2) - phi K α β H (0, 0)|) P := by
    intro H S C L hH
    refine Integrable.of_bound ((aesm_scaled (y := (0, 0)) hK hα hβ hH.meas le_rfl le_rfl
      (hρ0 j) hq).sub aestronglyMeasurable_const).norm (C + C) ?_
    filter_upwards [ae_QK hK.1 hα hβ (y := (0, 0)) le_rfl le_rfl hq] with a ha
    rw [Real.norm_eq_abs, abs_abs]
    refine (abs_sub _ _).trans (add_le_add (abs_phi_le hK.1 hH.bdd ?_ ?_)
      (abs_phi_le hK.1 hH.bdd le_rfl le_rfl))
    · exact mul_nonneg (hρ0 j).le ha.1
    · exact mul_nonneg (hρ0 j).le ha.2.1
  rw [← integral_add (hi hF) (hi hG)] at hj
  by_contra hcon
  push Not at hcon
  have hsub : {a | dist (stt q a) y < r} ⊆ {a | δ ≤
      |phi K α β F (ρ j * (stt q a).1, ρ j * (stt q a).2) - phi K α β F (0, 0)| +
      |phi K α β G (ρ j * (stt q a).1, ρ j * (stt q a).2) - phi K α β G (0, 0)|} := by
    intro a ha
    rcases lt_or_ge |phi K α β F (ρ j * (stt q a).1, ρ j * (stt q a).2) - phi K α β F (0, 0)| δ
      with h | h
    · exact (hcon (stt q a) j ha h).trans (le_add_of_nonneg_left (abs_nonneg _))
    · exact h.trans (le_add_of_nonneg_right (abs_nonneg _))
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := P) (ae_of_all _ fun a =>
    add_nonneg (abs_nonneg _) (abs_nonneg _)) ((hi hF).add (hi hG)) δ
  have := mul_le_mul_of_nonneg_left (measureReal_mono (μ := P) hsub) hδ.le
  exact absurd hj (not_lt.2 (this.trans hmk))

end IGBlueprint.Lib.N8_2Fin
