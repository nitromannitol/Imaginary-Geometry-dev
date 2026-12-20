import IGBlueprint.Lib.N14_4Coarsen
import IGBlueprint.Lib.N14_4Fiber

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N14_4

open IGBlueprint

/-- Erasing a different site leaves a coordinate unchanged. -/
theorem eval_eraseAt {n : ℕ} {i j : Fin n} (h : j ≠ i) :
    (fun a : Fin n → Curve => a j) ∘ eraseAt i = fun a => a j := by
  funext a
  exact Function.update_of_ne h _ _

/-- Under the conditional law with one site held fixed, all other single-site
resampling laws still hold. The pairwise ordering is also retained. -/
theorem ae_ordered_fiber {n : ℕ} {k : ℝ} {w : Word} {μ : Measure (Fin n → Curve)}
    [IsFiniteMeasure μ] (h : OrderedLaw k w μ) (j : Fin n) :
    ∀ᵐ x ∂μ.map (fun a => a j),
      (∀ᵐ a ∂condDistrib id (fun a => a j) μ x,
        ∀ i₁ i₂, i₁ < i₂ → OrderedPair (a i₁) (a i₂)) ∧
      ∀ i, i ≠ j → Given (condDistrib id (fun a => a j) μ x)
        (eraseAt i) (fun a => a i) (resample k w i) := by
  letI := h.1
  let H := fun a : Fin n → Curve => a j
  have hH : Measurable H := measurable_pi_apply j
  have hμ : condDistrib id H μ ∘ₘ μ.map H = μ := by
    rw [condDistrib_comp_map hH.aemeasurable aemeasurable_id, Measure.map_id]
  have hord : ∀ᵐ x ∂μ.map H, ∀ᵐ a ∂condDistrib id H μ x,
      ∀ i₁ i₂, i₁ < i₂ → OrderedPair (a i₁) (a i₂) :=
    Measure.ae_ae_of_ae_comp (hμ.symm ▸ h.2.1)
  have hsite : ∀ i : Fin n, ∀ᵐ x ∂μ.map H, i ≠ j →
      Given (condDistrib id H μ x) (eraseAt i) (fun a => a i) (resample k w i) := by
    intro i
    by_cases he : i = j
    · exact Eventually.of_forall fun _ hi => (hi he).elim
    · have hc := ae_given_condDistrib (measurable_eraseAt i) (measurable_pi_apply i) hH (h.2.2 i)
      rw [eval_eraseAt (Ne.symm he)] at hc
      exact hc.mono fun _ hx _ => hx
  exact hord.and (ae_all_iff.2 hsite)

/-- The fixed coordinate under its own conditional law is almost surely the prescribed value. -/
theorem ae_eval_condDistrib {n : ℕ} (μ : Measure (Fin n → Curve)) [IsFiniteMeasure μ]
    (j : Fin n) : ∀ᵐ x ∂μ.map (fun a => a j),
      ∀ᵐ a ∂condDistrib id (fun a => a j) μ x, a j = x := by
  let H := fun a : Fin n → Curve => a j
  have hH : Measurable H := measurable_pi_apply j
  have hmap : condDistrib H H μ =ᵐ[μ.map H] (condDistrib id H μ).map H :=
    condDistrib_comp hH.aemeasurable aemeasurable_id hH
  filter_upwards [hmap, condDistrib_self hH.aemeasurable] with x hx hy
  have he : (condDistrib id H μ x).map H = Measure.dirac x := by
    rw [← Kernel.map_apply _ hH, ← hx, hy, Kernel.id_apply]
  have hdir : ∀ᵐ y ∂(condDistrib id H μ x).map H, y = x := by
    rw [he]
    simp
  exact ae_of_ae_map hH.aemeasurable hdir

end IGBlueprint.Lib.N14_4
