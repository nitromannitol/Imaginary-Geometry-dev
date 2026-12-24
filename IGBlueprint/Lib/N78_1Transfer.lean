import Mathlib

/-!
# Node 78.1: passing almost sure statements to a law and through a conformal chart
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace IGBlueprint.Lib.N78_1Transfer

/-- A property which holds almost surely of `c x` holds almost surely under the law of `c`, without any
measurability of the property (disintegration of the pair `(c x, x)`). -/
theorem ae_map_of_ae {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [MeasurableEq β] (μ : Measure α) [IsFiniteMeasure μ] (c : α → β) (hc : Measurable c)
    (P : β → Prop) (h : ∀ᵐ x ∂μ, P (c x)) : ∀ᵐ y ∂μ.map c, P y := by
  have hf : Measurable fun x => (c x, x) := hc.prodMk measurable_id
  set ρ : Measure (β × α) := μ.map fun x => (c x, x) with hρ
  have hfst : ρ.fst = μ.map c := by
    rw [Measure.fst, hρ, Measure.map_map measurable_fst hf]
    rfl
  obtain ⟨E, hE, hEm, hEae⟩ : ∃ E : Set α, (∀ x ∈ E, P (c x)) ∧ MeasurableSet E ∧ ∀ᵐ x ∂μ, x ∈ E := by
    obtain ⟨t, hsub, htm, ht0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
    refine ⟨tᶜ, fun x hx => ?_, htm.compl, ?_⟩
    · by_contra hP
      exact hx (hsub hP)
    · exact measure_eq_zero_iff_ae_notMem.1 ht0
  have hgood : ∀ᵐ z ∂ρ, z.2 ∈ E ∧ c z.2 = z.1 := by
    have hm : MeasurableSet {z : β × α | z.2 ∈ E ∧ c z.2 = z.1} :=
      (hEm.preimage measurable_snd).inter
        (measurableSet_eq_fun (hc.comp measurable_snd) measurable_fst)
    rw [hρ, ae_map_iff hf.aemeasurable hm]
    exact hEae.mono fun x hx => ⟨hx, rfl⟩
  have : IsFiniteMeasure ρ := by rw [hρ]; infer_instance
  rw [← ρ.disintegrate ρ.condKernel] at hgood
  have h2 := Measure.ae_ae_of_ae_compProd hgood
  rw [hfst] at h2
  filter_upwards [h2] with y hy
  obtain ⟨x, hxE, hxc⟩ := hy.exists
  exact hxc ▸ hE x hxE

/-- A null set pulls back to a null set through the inverse of a holomorphic chart. -/
theorem ae_comp_chart {H U : Set ℂ} (hH : MeasurableSet H) (f g : ℂ → ℂ) (hf : DifferentiableOn ℂ f H)
    (hU : MeasurableSet U) (hg : ∀ z ∈ U, g z ∈ H) (hfg : ∀ z ∈ U, f (g z) = z) (P : ℂ → Prop)
    (h : ∀ᵐ z ∂volume.restrict H, P z) : ∀ᵐ x ∂volume.restrict U, P (g x) := by
  rw [ae_restrict_iff' hH] at h
  have hN : volume {z | ¬ (z ∈ H → P z)} = 0 := ae_iff.1 h
  have h0 : volume (f '' {z | ¬ (z ∈ H → P z)}) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ hN
    exact (hf.restrictScalars ℝ).mono fun z hz => (Classical.not_imp.1 hz).1
  rw [ae_restrict_iff' hU, ae_iff]
  refine measure_mono_null (fun x hx => ?_) h0
  obtain ⟨hxU, hxP⟩ := Classical.not_imp.1 hx
  exact ⟨g x, fun k => hxP (k (hg x hxU)), hfg x hxU⟩

end IGBlueprint.Lib.N78_1Transfer
