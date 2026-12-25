import MoT.S07BA
import MoT.S07BDef

/-!
# The abstract Gaussian coupling: tower rule
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S07B

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}

theorem norm_cexp_mean_var (x v : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ) - (v : ℂ) / 2)‖ = Real.exp (-v / 2) := by
  rw [Complex.norm_exp]
  congr 1
  have : (v : ℂ) / 2 = ((v / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.sub_re, Complex.ofReal_re]
  simp
  ring

theorem norm_cexp_mean_var_le (x : ℝ) {v : ℝ} (hv : 0 ≤ v) : ‖Complex.exp (Complex.I * (x : ℂ) - (v : ℂ) / 2)‖ ≤ 1 := by
  rw [norm_cexp_mean_var]
  exact Real.exp_le_one_iff.2 (by linarith)

/-- **Tower rule with optional sampling**, for a general process `Y` whose stopped process is a bounded martingale with almost surely
continuous paths: from `E[Z | 𝓕_τ] = Y_τ` to `E[Z | 𝓕_σ] = Y_σ` on `{σ ≤ τ}`. -/
theorem condExp_stoppedValue_on {Y : ℝ≥0 → Ω → ℂ} {Z : Ω → ℂ} {τ σ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hτf : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hY : Martingale (stoppedProcess Y τ) 𝓕 P) (hc : ∀ᵐ ω ∂P, Continuous (stoppedProcess Y τ · ω))
    (hb : ∀ᵐ ω ∂P, ∀ t, ‖stoppedProcess Y τ t ω‖ ≤ 1) (hZ : Integrable Z P)
    (hZY : P[Z | hτ.measurableSpace] =ᵐ[P] stoppedValue Y τ) (hσ : IsStoppingTime 𝓕 σ) :
    ∀ᵐ ω ∂P, σ ω ≤ τ ω → (P[Z | hσ.measurableSpace]) ω = stoppedValue Y σ ω := by
  have hinf : ∀ᵐ ω ∂P, Tendsto (stoppedProcess Y τ · ω) atTop (𝓝 (stoppedValue Y τ ω)) := by
    filter_upwards [hτf] with ω h
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop s] with t ht
    simp only [stoppedProcess, stoppedValue]
    rw [min_eq_right (by rw [← hs]; exact WithTop.coe_le_coe.2 ht)]
  set V := valAt (stoppedProcess Y τ) (stoppedValue Y τ) σ with hV
  set B : Set Ω := {ω | σ ω ≤ τ ω} with hB
  have hBσ : MeasurableSet[hσ.measurableSpace] B := hσ.measurableSet_le_stopping_time hτ
  have hBm : MeasurableSet B := hσ.measurableSpace_le _ hBσ
  have hVm : AEStronglyMeasurable[hσ.measurableSpace] V P := aestronglyMeasurable_valAt hY.stronglyAdapted hc hinf hσ
  have hVi : Integrable V P := Integrable.of_bound (hVm.mono hσ.measurableSpace_le) 1
    ((norm_valAt_le hb hinf).mono fun ω h => h.2)
  have key : B.indicator V =ᵐ[P] P[B.indicator Z | hσ.measurableSpace] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hσ.measurableSpace_le (hZ.indicator hBm)
      (fun _ _ _ => (hVi.indicator hBm).integrableOn) (fun A hA _ => ?_) ?_
    swap
    · obtain ⟨g, hg, he⟩ := hVm
      exact ⟨B.indicator g, hg.indicator hBσ, he.mono fun ω h => by by_cases hω : ω ∈ B <;> simp [hω, h]⟩
    have hABτ : MeasurableSet[hτ.measurableSpace] (A ∩ B) :=
      ((IsStoppingTime.measurableSet_min_iff hσ hτ _).1 (hσ.measurableSet_inter_le hτ A hA)).2
    rw [setIntegral_indicator hBm, setIntegral_indicator hBm, setIntegral_valAt hY hc hb hinf hσ (hA.inter hBσ),
      ← setIntegral_condExp hτ.measurableSpace_le hZ hABτ]
    exact integral_congr_ae (ae_restrict_of_ae hZY.symm)
  filter_upwards [key, condExp_indicator (m := hσ.measurableSpace) hZ hBσ, hτf] with ω h1 h2 h3 h4
  have h5 : ω ∈ B := h4
  rw [h2, indicator_of_mem h5, indicator_of_mem h5] at h1
  have h6 : σ ω ≠ ⊤ := fun h => h3 (top_le_iff.1 (h ▸ h4))
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 h6
  rw [← h1, hV]
  have h7 : (s : WithTop ℝ≥0) ≤ τ ω := by rw [hs]; exact h4
  simp only [valAt, stoppedValue, stoppedProcess, ← hs]
  have h8 : ((s : WithTop ℝ≥0)).untopA = s := rfl
  rw [ite_eq_right WithTop.coe_ne_top, h8, min_eq_left h7, h8]

section Coupling

variable {N : Type*} [AddCommGroup N] [Module ℝ N] {τ σ : Ω → WithTop ℝ≥0}
  {X : N → Ω → ℝ} {M : N → ℝ≥0 → Ω → ℝ} {C : N → N → ℝ≥0 → Ω → ℝ}

theorem expProc_stopped (m c : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    stoppedProcess (expProc m c) τ t ω =
      Complex.exp (Complex.I * ((stoppedProcess m τ t ω : ℝ) : ℂ) - ((stoppedProcess c τ t ω : ℝ) : ℂ) / 2) := rfl

theorem coe_untopA_min_le (t : ℝ≥0) (s : WithTop ℝ≥0) : (((min (t : WithTop ℝ≥0) s).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ s := by
  rw [min_comm, coe_untopA_min]
  exact min_le_left _ _

theorem integrable_cexp {Y : Ω → ℝ} (h : AEMeasurable Y P) : Integrable (fun ω => Complex.exp (Complex.I * (Y ω : ℂ))) P := by
  refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω => ?_)
  · exact (Complex.measurable_exp.comp_aemeasurable ((Complex.measurable_ofReal.comp_aemeasurable h).const_mul _)).aestronglyMeasurable
  · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem condExp_eq_on' (h : GaussCoupling 𝓕 τ P X M C) (hσ : IsStoppingTime 𝓕 σ) (φ : N) :
    ∀ᵐ ω ∂P, σ ω ≤ τ ω →
      (P[fun ω => Complex.exp (Complex.I * (X φ ω : ℂ)) | hσ.measurableSpace]) ω = stoppedValue (expProc (M φ) (C φ φ)) σ ω := by
  refine condExp_stoppedValue_on h.stop h.finite (h.mart φ) ?_ ?_ (integrable_cexp (h.measX φ)) (h.terminal φ) hσ
  · filter_upwards [h.contM φ, h.contC φ] with ω h1 h2
    simp only [expProc_stopped]
    fun_prop
  · filter_upwards [h.nonneg φ] with ω h1 t
    rw [expProc_stopped]
    exact norm_cexp_mean_var_le _ (h1 _ (coe_untopA_min_le t (τ ω)))

end Coupling

end MoT.S07B
