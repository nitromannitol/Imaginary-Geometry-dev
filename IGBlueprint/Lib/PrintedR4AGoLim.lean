import Mathlib

/-!
# A conditional expectation computed by a bounded limit

If bounded functions converge almost everywhere, and their conditional expectations are given by
functions which converge, then the limit of the latter is the conditional expectation of the limit.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV.R4A

theorem condExp_eq_of_tendsto_bounded {Ω : Type*} {G m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {f F : ℕ → Ω → ℂ} {g H : Ω → ℂ}
    (hf : ∀ n, AEStronglyMeasurable (f n) P) (hbd : ∀ n, ∀ᵐ ω ∂P, ‖f n ω‖ ≤ 1)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω)))
    (hce : ∀ n, P[f n | G] =ᵐ[P] F n)
    (hF : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (H ω))) :
    P[g | G] =ᵐ[P] H := by
  have hg : AEStronglyMeasurable g P := aestronglyMeasurable_of_tendsto_ae _ hf hlim
  have hgb : ∀ᵐ ω ∂P, ‖g ω‖ ≤ 1 := by
    filter_upwards [hlim, ae_all_iff.2 hbd] with ω h1 h2
    exact le_of_tendsto' h1.norm h2
  have hfi : ∀ n, Integrable (f n) P := fun n => Integrable.of_bound (hf n) 1 (hbd n)
  have hgi : Integrable g P := Integrable.of_bound hg 1 hgb
  have h0 : Tendsto (fun n => ∫ ω, ‖f n ω - g ω‖ ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun n ω => ‖f n ω - g ω‖) (f := fun _ => (0 : ℝ)) (fun _ => 2)
      (fun n => ((hf n).sub hg).norm) (integrable_const _)
      (fun n => by
        filter_upwards [hbd n, hgb] with ω h1 h2
        rw [norm_norm]
        exact (norm_sub_le _ _).trans (by linarith))
      (by
        filter_upwards [hlim] with ω h
        simpa using (h.sub_const (g ω)).norm)
    simpa using this
  have h1 : Tendsto (fun n => eLpNorm (P[f n | G] - P[g | G]) 1 P) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => eLpNorm (f n - g) 1 P) atTop (𝓝 0) := by
      have e : ∀ n, eLpNorm (f n - g) 1 P = ENNReal.ofReal (∫ ω, ‖f n ω - g ω‖ ∂P) := fun n => by
        rw [eLpNorm_one_eq_lintegral_enorm]
        exact (ofReal_integral_norm_eq_lintegral_enorm ((hfi n).sub hgi)).symm
      simp_rw [e]
      simpa using ENNReal.tendsto_ofReal h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun n => ?_
    rw [eLpNorm_congr_ae (condExp_sub (hfi n) hgi G).symm]
    exact eLpNorm_one_condExp_le_eLpNorm _
  obtain ⟨ns, hns, h3⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (fun n => integrable_condExp.aestronglyMeasurable)
    integrable_condExp.aestronglyMeasurable h1).exists_seq_tendsto_ae
  filter_upwards [h3, hF, ae_all_iff.2 hce] with ω h3 hF hce
  refine tendsto_nhds_unique h3 ?_
  simp_rw [hce]
  exact hF.comp hns.tendsto_atTop

end IGBlueprint.PrintedIV.R4A
