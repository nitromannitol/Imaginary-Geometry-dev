import IGBlueprint.Lib.N80_5FinMlfGrn
import IGBlueprint.Lib.N11_1FinDec

/-!
# Node 80.5, `MeanLimitF`: the source of a plateau times a harmonic function

For `ψ` smooth with compact support and `g` harmonic near `z`,
`|negLap (ψ g) z| ≤ C (|g z| + ‖∇ g z‖)`, with `C` which depends only on `ψ`. So the sources of harmonic functions which converge locally
uniformly converge uniformly on compact sets.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N80_5FinMlf

open IGBlueprint IGBlueprint.Lib LQGMetric N26_1Fin

theorem d2_mul {f g : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) (v : ℂ) :
    d2 (f * g) v z = f z * d2 g v z + 2 * (fderiv ℝ f z v * fderiv ℝ g z v) + g z * d2 f v z := by
  have hf1 : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ f w := by
    filter_upwards [hf.eventually (by simp)] with w hw using hw.differentiableAt (by simp)
  have hg1 : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ g w := by
    filter_upwards [hg.eventually (by simp)] with w hw using hw.differentiableAt (by simp)
  have e1 : (fun w => fderiv ℝ (f * g) w v) =ᶠ[𝓝 z] fun w => f w * fderiv ℝ g w v + g w * fderiv ℝ f w v := by
    filter_upwards [hf1, hg1] with w h1 h2
    rw [fderiv_mul h1 h2]; rfl
  have hf2 : DifferentiableAt ℝ (fun w => fderiv ℝ f w v) z :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply (differentiableAt_const v)
  have hg2 : DifferentiableAt ℝ (fun w => fderiv ℝ g w v) z :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply (differentiableAt_const v)
  have hf0 := hf1.self_of_nhds
  have hg0 := hg1.self_of_nhds
  unfold d2
  have e2 := ((hf0.hasFDerivAt.mul hg2.hasFDerivAt).add (hg0.hasFDerivAt.mul hf2.hasFDerivAt)).fderiv
  have e3 : fderiv ℝ (fun w => f w * fderiv ℝ g w v + g w * fderiv ℝ f w v) z = _ := e2
  rw [e1.fderiv_eq, e3]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem negLap_mul_harm {f g : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (hg : InnerProductSpace.HarmonicAt g z) :
    negLap (f * g) z = g z * negLap f z -
      (fderiv ℝ f z 1 * fderiv ℝ g z 1 + fderiv ℝ f z Complex.I * fderiv ℝ g z Complex.I) / π := by
  have h0 := negLap_harmonic hg
  unfold negLap at h0 ⊢
  rw [d2_mul hf hg.1, d2_mul hf hg.1]
  have hπ := Real.pi_pos.ne'
  field_simp at h0 ⊢
  linear_combination f z * h0

/-- The bound of the source. -/
theorem negLap_bound {ψ : ℂ → ℝ} (hψ : smooth ψ) (hc : HasCompactSupport ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : ℂ → ℝ) (z : ℂ), InnerProductSpace.HarmonicAt g z →
      |negLap (ψ * g) z| ≤ C * (|g z| + ‖fderiv ℝ g z‖) := by
  have h1 : Continuous (negLap ψ) := continuous_iff_continuousAt.2 fun z =>
    (contDiffAt_negLap hψ.contDiffAt).continuousAt
  have h1c : HasCompactSupport (negLap ψ) := by
    refine hc.mono' (Function.support_subset_iff'.2 fun z hz => ?_)
    rw [N22_1Fin.negLap_congr (notMem_tsupport_iff_eventuallyEq.1 hz)]
    exact negLap_harmonic (InnerProductSpace.harmonicAt_const 0)
  have h2 : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  obtain ⟨a, ha⟩ := h1c.exists_bound_of_continuous h1
  obtain ⟨b, hb⟩ := (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous h2
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 0)
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0)
  refine ⟨a + b * 2 / π + 1, by positivity, fun g z hg => ?_⟩
  rw [negLap_mul_harm (hψ.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) hg]
  have e : ∀ v : ℂ, ‖v‖ = 1 → |fderiv ℝ ψ z v * fderiv ℝ g z v| ≤ b * ‖fderiv ℝ g z‖ := fun v hv => by
    rw [abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) hb0
    · have := (fderiv ℝ ψ z).le_opNorm v
      rw [hv, mul_one] at this
      exact this.trans (hb z)
    · have := (fderiv ℝ g z).le_opNorm v
      rw [hv, mul_one] at this
      exact this
  have e1 := e 1 (by simp)
  have e2 := e Complex.I (by simp)
  have e3 : |g z * negLap ψ z| ≤ a * |g z| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (ha z) (abs_nonneg _)
  have e4 : |(fderiv ℝ ψ z 1 * fderiv ℝ g z 1 + fderiv ℝ ψ z Complex.I * fderiv ℝ g z Complex.I) / π| ≤
      b * 2 / π * ‖fderiv ℝ g z‖ := by
    rw [abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]
    refine ((abs_add_le _ _).trans (add_le_add e1 e2)).trans_eq ?_
    field_simp
    ring
  refine (abs_sub _ _).trans ((add_le_add e3 e4).trans ?_)
  have p1 : 0 ≤ b * 2 / π := by positivity
  nlinarith [abs_nonneg (g z), norm_nonneg (fderiv ℝ g z), mul_nonneg p1 (abs_nonneg (g z)),
    mul_nonneg ha0 (norm_nonneg (fderiv ℝ g z))]

/-- Harmonic functions which are small on a neighbourhood of a compact set have small sources there. -/
theorem source_small {ψ : ℂ → ℝ} (hψ : smooth ψ) (hc : HasCompactSupport ψ) {Ω K : Set ℂ} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (g : ℕ → ℂ → ℝ)
    (hg : ∀ C : Set ℂ, IsCompact C → C ⊆ Ω → ∀ᶠ n in atTop, ∀ z ∈ C, InnerProductSpace.HarmonicAt (g n) z)
    (h0 : ∀ C : Set ℂ, IsCompact C → C ⊆ Ω → ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ C, |g n z| ≤ ε)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ z ∈ K, |negLap (ψ * g n) z| ≤ ε := by
  obtain ⟨C, hC, hb⟩ := negLap_bound hψ hc
  obtain ⟨r, hr, hrΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  set δ := ε / (C * (1 + 8 / r)) with hδ
  have hδ0 : 0 < δ := by positivity
  filter_upwards [hg _ (hK.cthickening (r := r)) hrΩ, h0 _ (hK.cthickening (r := r)) hrΩ δ hδ0] with n h1 h2 z hz
  have hball : ball z r ⊆ cthickening r K :=
    (ball_subset_thickening hz r).trans (thickening_subset_cthickening r K)
  have h3 := N11_1FinDec.grad_ball hr hδ0 (u := g n) (z := z) (fun w hw => h1 w (hball hw)) fun w hw => h2 w (hball hw)
  have h4 := h2 z (hball (mem_ball_self hr))
  refine (hb (g n) z (h1 z (hball (mem_ball_self hr)))).trans ?_
  calc C * (|g n z| + ‖fderiv ℝ (g n) z‖) ≤ C * (δ + 8 * δ / r) :=
        mul_le_mul_of_nonneg_left (add_le_add h4 h3) hC.le
    _ = ε := by rw [hδ]; field_simp

end IGBlueprint.Lib.N80_5FinMlf
