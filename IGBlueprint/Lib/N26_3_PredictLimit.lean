import IGBlueprint.Lib.N26_3_MeanCost

/-! 26.3: a phase which is a limit of nearly read phases is predicted. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem predict_limit {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → X} (hz : AEMeasurable Z P)
    {U : Window} {h : Ω → Fld U} (hh : AEMeasurable h P)
    {φ : Test U} {T : ℕ → Test U} {c : ℕ → ℝ}
    (ht : ∀ g : Fld U, Tendsto (fun n => g (T n)) atTop (𝓝 (g φ)))
    (hc : Tendsto c atTop (𝓝 0))
    (hp : ∀ n, Cost P Z (fun x => cis (h x (T n))) (c n)) :
    Predict P Z (fun x => cis (h x φ)) := by
  intro ε hε
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hnorm : ∀ y : ℝ, ‖cis y‖ = 1 := fun y => by
    unfold cis
    exact Complex.norm_exp_ofReal_mul_I y
  have hY : ∀ ψ : Test U, AEStronglyMeasurable (fun x => cis (h x ψ)) P := fun ψ =>
    (hcis.measurable.comp_aemeasurable
      ((LQGMetric.measurable_distOn_apply ψ).comp_aemeasurable hh)).aestronglyMeasurable
  have h2 : ∀ (a b : ℂ), ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖a - b‖ ≤ 2 := fun a b ha hb =>
    (norm_sub_le a b).trans (by linarith)
  have hlim : Tendsto (fun n => ∫ x, ‖cis (h x φ) - cis (h x (T n))‖ ∂P) atTop
      (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 2)
      (fun n => ((hY φ).sub (hY (T n))).norm) (integrable_const _) (fun n => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · rw [norm_norm]
      exact h2 _ _ (hnorm _).le (hnorm _).le
    · have h1 : Tendsto (fun n => cis (h x (T n))) atTop (𝓝 (cis (h x φ))) :=
        (hcis.tendsto _).comp (ht (h x))
      have h3 := ((tendsto_const_nhds (x := cis (h x φ))).sub h1).norm
      rwa [sub_self, norm_zero] at h3
  rw [integral_zero] at hlim
  obtain ⟨n, hn1, hn2⟩ := ((hlim.eventually (gt_mem_nhds (half_pos hε))).and
    (hc.eventually (gt_mem_nhds (half_pos hε)))).exists
  obtain ⟨g, hg, hgu, hge⟩ := hp n
  refine ⟨g, hg, hgu, ?_⟩
  have hgZ : AEStronglyMeasurable (fun x => g (Z x)) P :=
    (hg.comp_aemeasurable hz).aestronglyMeasurable
  have hI : ∀ (u v : Ω → ℂ), AEStronglyMeasurable u P → AEStronglyMeasurable v P →
      (∀ x, ‖u x‖ ≤ 1) → (∀ x, ‖v x‖ ≤ 1) → Integrable (fun x => ‖u x - v x‖) P := by
    intro u v hu hv hu1 hv1
    refine Integrable.of_bound (hu.sub hv).norm 2 (ae_of_all _ fun x => ?_)
    rw [norm_norm]
    exact h2 _ _ (hu1 x) (hv1 x)
  have i1 := hI _ _ (hY φ) (hY (T n)) (fun x => (hnorm _).le) (fun x => (hnorm _).le)
  have i2 := hI _ _ (hY (T n)) hgZ (fun x => (hnorm _).le) (fun x => hgu _)
  have i3 := hI _ _ (hY φ) hgZ (fun x => (hnorm _).le) (fun x => hgu _)
  have h3 : (∫ x, ‖cis (h x φ) - g (Z x)‖ ∂P) ≤
      ∫ x, (‖cis (h x φ) - cis (h x (T n))‖ + ‖cis (h x (T n)) - g (Z x)‖) ∂P :=
    integral_mono i3 (i1.add i2) fun x => norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [integral_add i1 i2] at h3
  linarith

end IGBlueprint.Lib.N26_3
