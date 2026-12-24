import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N22_1Fin

/-!
# Node 72.7, `AbsCut`: from each fibre to the mixture

`F` is the past, `G` the rest, `K` the law of the rest given the past. `mix_miss`: a Borel set of pairs which is null in the fibre is missed. `mix_full`: a set which is full for
each parameter `t`, and null-measurable for each mixture, holds for the image of the pair, if in each fibre the law of the image is dominated.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N72_7Fin.Acn

open IGBlueprint IGBlueprint.Lib

variable {Ω X Y A B : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B]
  {ν : Measure Ω} [IsFiniteMeasure ν] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}

/-- **A Borel set of pairs which is null in the fibre is missed.** -/
theorem mix_miss [Nonempty Y] (h : Given ν F G K) {E : Set (X × Y)} (hE : MeasurableSet E) :
    ∀ᵐ x ∂ν, K (F x) (Prod.mk (F x) ⁻¹' E) = 0 → (F x, G x) ∉ E := by
  obtain ⟨κ, hκ, h1, h2⟩ := N1_1.map_pair_eq_compProd h
  have hF : AEMeasurable F ν := h.1
  have hm : Measurable fun z => κ z (Prod.mk z ⁻¹' E) := Kernel.measurable_kernel_prodMk_left hE
  set D : Set X := {z | κ z (Prod.mk z ⁻¹' E) = 0} with hD
  have hDm : MeasurableSet D := hm (measurableSet_singleton 0)
  have h3 : (ν.map F ⊗ₘ κ) {q | q.1 ∈ D ∧ q ∈ E} = 0 := by
    have hS : MeasurableSet {q : X × Y | q.1 ∈ D ∧ q ∈ E} := (measurable_fst hDm).inter hE
    rw [Measure.compProd_apply hS]
    refine (lintegral_congr fun z => ?_).trans lintegral_zero
    by_cases hz : z ∈ D
    · exact measure_mono_null (fun y hy => hy.2) hz
    · have : Prod.mk z ⁻¹' {q : X × Y | q.1 ∈ D ∧ q ∈ E} = ∅ := by ext y; simp [hz]
      rw [this, measure_empty]
  rw [← h2] at h3
  have h4 : ∀ᵐ q ∂ν.map fun ω => (F ω, G ω), ¬ (q.1 ∈ D ∧ q ∈ E) := measure_eq_zero_iff_ae_notMem.1 h3
  filter_upwards [ae_of_ae_map (h.1.prodMk h.2.1) h4, ae_of_ae_map hF h1] with x a1 a2 a3 a4
  exact a1 ⟨by show κ (F x) _ = 0; rw [a2]; exact a3, a4⟩

/-- **From each parameter to the mixture.** -/
theorem mix_full [Nonempty Y] (h : Given ν F G K) {a : X → A} (ha : Measurable a) {φ : X × Y → B} (hφ : Measurable φ) (η : Kernel A B) [IsMarkovKernel η]
    {D : Set X} (hD : MeasurableSet D) {Q : Set (A × B)} (hQ : NullMeasurableSet Q (((ν.map F).restrict D).map a ⊗ₘ η))
    (hf : ∀ z ∈ D, ∀ᵐ g ∂η (a z), (a z, g) ∈ Q) (hac : ∀ z ∈ D, (K z).map (fun y => φ (z, y)) ≪ η (a z)) :
    ∀ᵐ x ∂ν, F x ∈ D → (a (F x), φ (F x, G x)) ∈ Q := by
  set μ := ((ν.map F).restrict D).map a with hμ
  set m := μ ⊗ₘ η with hm
  obtain ⟨T, hTQ, hTm, hTe⟩ := hQ.exists_measurable_subset_ae_eq
  have h1 : ∀ᵐ t ∂μ, ∀ᵐ g ∂η t, ((t, g) ∈ T ↔ (t, g) ∈ Q) := Measure.ae_ae_of_ae_compProd (hTe.mem_iff)
  have h2 : ∀ᵐ z ∂(ν.map F).restrict D, η (a z) (Prod.mk (a z) ⁻¹' Tᶜ) = 0 := by
    filter_upwards [ae_of_ae_map ha.aemeasurable h1, ae_restrict_mem hD] with z b1 b2
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [b1, hf z b2] with g c1 c2 c3
    exact c3 (c1.2 c2)
  have h3 : ∀ᵐ x ∂ν, F x ∈ D → η (a (F x)) (Prod.mk (a (F x)) ⁻¹' Tᶜ) = 0 := ae_of_ae_map h.1 ((ae_restrict_iff' hD).1 h2)
  have hE : MeasurableSet {q : X × Y | (a q.1, φ q) ∈ Tᶜ} := ((ha.comp measurable_fst).prodMk hφ) hTm.compl
  filter_upwards [h3, mix_miss h hE] with x b1 b2 hx
  have b3 : K (F x) (Prod.mk (F x) ⁻¹' {q : X × Y | (a q.1, φ q) ∈ Tᶜ}) = 0 := by
    have hs : MeasurableSet (Prod.mk (a (F x)) ⁻¹' Tᶜ) := measurable_prodMk_left hTm.compl
    have b4 := hac _ hx (b1 hx)
    rwa [Measure.map_apply (show Measurable fun y => φ (F x, y) from hφ.comp measurable_prodMk_left) hs] at b4
  exact hTQ (not_not.1 (b2 b3))

end IGBlueprint.Lib.N72_7Fin.Acn
