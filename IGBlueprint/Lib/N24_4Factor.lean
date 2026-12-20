import IGBlueprint.Lib.N24_4

/-! Pass mixing to an almost surely equivariant observable. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace IGBlueprint.Lib.N24_4

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
  {T : Ω → Ω} {S : X → X} {R : Ω → X}

theorem ae_iterate (hT : Measurable T) (hp : P.map T = P)
    (he : (S ∘ R) =ᵐ[P] (R ∘ T)) (n : ℕ) :
    (S^[n] ∘ R) =ᵐ[P] (R ∘ T^[n]) := by
  induction n with
  | zero => exact EventuallyEq.rfl
  | succ n ih =>
    have hh := ae_of_ae_map hT.aemeasurable (hp.symm ▸ ih)
    filter_upwards [he,hh] with p hp' hh'
    simp only [Function.comp_apply,Function.iterate_succ_apply]
    exact (congrArg S^[n] hp').trans hh'

theorem ae_iterate_measurable {Q : Measure X} (hS : HasLawOn Q S Q) (n : ℕ) :
    AEMeasurable S^[n] Q := by
  induction n with
  | zero => exact aemeasurable_id
  | succ n ih =>
    rw [Function.iterate_succ]
    exact AEMeasurable.comp_aemeasurable (hS.2.symm ▸ ih) hS.1

theorem mix_factor (hT : Measurable T) (hp : P.map T = P) (hr : Measurable R)
    (hS : HasLawOn (P.map R) S (P.map R)) (he : (S ∘ R) =ᵐ[P] (R ∘ T))
    (hmix : ∀ A B, MeasurableSet A → MeasurableSet B →
      Tendsto (corr P T A B) atTop (𝓝 (P.real A * P.real B)))
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (corr (P.map R) S A B) atTop (𝓝 ((P.map R).real A * (P.map R).real B)) := by
  have eq {C : Set X} (hC : MeasurableSet C) : (P.map R).real C = P.real (R ⁻¹' C) := by
    rw [measureReal_def,Measure.map_apply hr hC,measureReal_def]
  rw [eq hA,eq hB]
  refine (hmix _ _ (hr hA) (hr hB)).congr fun n => ?_
  have hC := hA.nullMeasurableSet.inter ((ae_iterate_measurable hS n).nullMeasurableSet_preimage hB)
  unfold corr
  rw [show (P.map R).real (A ∩ S^[n] ⁻¹' B) = P.real (R ⁻¹' (A ∩ S^[n] ⁻¹' B)) by
    rw [measureReal_def,Measure.map_apply₀ hr.aemeasurable hC,measureReal_def]]
  apply measureReal_congr
  filter_upwards [ae_iterate hT hp he n] with p hp'
  simp only [Function.comp_apply] at hp'
  simp only [mem_preimage,mem_inter_iff,hp']

end IGBlueprint.Lib.N24_4
