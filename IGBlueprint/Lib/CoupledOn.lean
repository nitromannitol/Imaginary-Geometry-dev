import IGBlueprint.Laws
import Mathlib.Probability.ProductMeasure

/-!
# Couplings supported on a relation

`CoupledOn E μ ν`: some coupling of `μ` and `ν` gives full mass to `E`. Two stability
properties are proved here:
* countable products of couplings (`coupledOn_pi`);
* mixtures, when the couplings are given by a measurable kernel (`coupledOn_bind_of_kernel`).

The mixture statement without a measurable choice of couplings (answer `017-2`, §3, "closed
convex set") is `coupledOn_bind` in `IGBlueprint.Lib.CoupledMix`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.CoupledOn

open IGBlueprint

variable {X : Type} [MeasurableSpace X]

/-- Some coupling of `μ` and `ν` is carried by `E`. -/
def CoupledOn (E : Set (X × X)) (μ ν : Measure X) : Prop :=
  ∃ J : Measure (X × X), Coupling J μ ν ∧ J Eᶜ = 0

theorem isProb_of_coupling {J : Measure (X × X)} {μ ν : Measure X} [IsProbabilityMeasure μ]
    (h : Coupling J μ ν) : IsProbabilityMeasure J := by
  constructor
  have e := congrArg (fun ρ : Measure X => ρ univ) h.1
  simp only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
    measure_univ] at e
  exact e

theorem coupledOn_mono {E F : Set (X × X)} (hEF : E ⊆ F) {μ ν : Measure X}
    (h : CoupledOn E μ ν) : CoupledOn F μ ν := by
  obtain ⟨J, hJ, h0⟩ := h
  exact ⟨J, hJ, measure_mono_null (compl_subset_compl.2 hEF) h0⟩

/-- **Countable products.** Couplings of the factors carried by `E` give a coupling of the
product measures carried by the coordinatewise relation. -/
theorem coupledOn_pi {E : Set (X × X)} (hE : MeasurableSet E) (μ ν : ℕ → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (h : ∀ i, CoupledOn E (μ i) (ν i)) :
    CoupledOn {p : (ℕ → X) × (ℕ → X) | ∀ i, (p.1 i, p.2 i) ∈ E}
      (Measure.infinitePi μ) (Measure.infinitePi ν) := by
  choose J hJ hJE using h
  haveI : ∀ i, IsProbabilityMeasure (J i) := fun i => isProb_of_coupling (hJ i)
  let Φ : (ℕ → X × X) → (ℕ → X) × (ℕ → X) := fun p => (fun i => (p i).1, fun i => (p i).2)
  have hΦ : Measurable Φ := by
    refine Measurable.prodMk ?_ ?_
    · exact measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i)
    · exact measurable_pi_iff.2 fun i => measurable_snd.comp (measurable_pi_apply i)
  refine ⟨(Measure.infinitePi J).map Φ, ⟨?_, ?_⟩, ?_⟩
  · rw [Measure.map_map measurable_fst hΦ]
    have e : Prod.fst ∘ Φ = fun (p : ℕ → X × X) i => Prod.fst (p i) := rfl
    rw [e, Measure.infinitePi_map_pi J (fun _ => measurable_fst)]
    congr 1
    funext i
    exact (hJ i).1
  · rw [Measure.map_map measurable_snd hΦ]
    have e : Prod.snd ∘ Φ = fun (p : ℕ → X × X) i => Prod.snd (p i) := rfl
    rw [e, Measure.infinitePi_map_pi J (fun _ => measurable_snd)]
    congr 1
    funext i
    exact (hJ i).2
  · have hS : MeasurableSet {p : (ℕ → X) × (ℕ → X) | ∀ i, (p.1 i, p.2 i) ∈ E} := by
      have e : {p : (ℕ → X) × (ℕ → X) | ∀ i, (p.1 i, p.2 i) ∈ E} =
          ⋂ i, (fun p : (ℕ → X) × (ℕ → X) => (p.1 i, p.2 i)) ⁻¹' E := by
        ext p; simp
      rw [e]
      exact MeasurableSet.iInter fun i =>
        (((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd)) hE
    rw [Measure.map_apply hΦ hS.compl]
    have e : Φ ⁻¹' {p : (ℕ → X) × (ℕ → X) | ∀ i, (p.1 i, p.2 i) ∈ E}ᶜ =
        ⋃ i, (fun p : ℕ → X × X => p i) ⁻¹' Eᶜ := by
      ext p
      simp [Φ]
    rw [e]
    refine measure_iUnion_null fun i => ?_
    rw [← Measure.map_apply (measurable_pi_apply i) hE.compl, Measure.infinitePi_map_eval]
    exact hJE i

/-- **Mixtures with a measurable choice of couplings.** -/
theorem coupledOn_bind_of_kernel {Λ : Type} [MeasurableSpace Λ] {E : Set (X × X)}
    (hE : MeasurableSet E) (m : Measure Λ) (κ₁ κ₂ : Λ → Measure X)
    (h₁ : Measurable κ₁) (h₂ : Measurable κ₂) (J : Λ → Measure (X × X)) (hJm : Measurable J)
    (hJ : ∀ᵐ l ∂m, Coupling (J l) (κ₁ l) (κ₂ l) ∧ J l Eᶜ = 0) :
    CoupledOn E (m.bind κ₁) (m.bind κ₂) := by
  refine ⟨m.bind J, ⟨?_, ?_⟩, ?_⟩
  · ext s hs
    rw [Measure.map_apply measurable_fst hs, Measure.bind_apply (measurable_fst hs)
      hJm.aemeasurable, Measure.bind_apply hs h₁.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hJ] with l hl
    rw [← Measure.map_apply measurable_fst hs, hl.1.1]
  · ext s hs
    rw [Measure.map_apply measurable_snd hs, Measure.bind_apply (measurable_snd hs)
      hJm.aemeasurable, Measure.bind_apply hs h₂.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hJ] with l hl
    rw [← Measure.map_apply measurable_snd hs, hl.1.2]
  · rw [Measure.bind_apply hE.compl hJm.aemeasurable]
    have h0 : (fun l => J l Eᶜ) =ᵐ[m] fun _ => 0 := by
      filter_upwards [hJ] with l hl
      exact hl.2
    rw [lintegral_congr_ae h0, lintegral_zero]

end IGBlueprint.Lib.CoupledOn
