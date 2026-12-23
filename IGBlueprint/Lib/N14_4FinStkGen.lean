import IGBlueprint.Lib.N14_4FinStkDefs
import IGBlueprint.Lib.N14_4Coarsen
import IGBlueprint.Lib.N14_1Given

/-!
# Node 14.4, step 5: conditional laws and more conditions

`disint`: integrals through the conditional law. `fib_map`: a conditional law read from the conditional law of the whole space.
`weaken`: given `T F`, if `A` is independent of `(F, G)`, then `A` may be added to the condition `F` of `G`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N14_4FinStk
open IGBlueprint

variable {Ω X Y Z A : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z] [MeasurableSpace A] {P : Measure Ω} [IsFiniteMeasure P]

theorem disint {H : Ω → Z} (hH : Measurable H) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂P = ∫⁻ z, ∫⁻ ω, f ω ∂(condDistrib id H P z) ∂(P.map H) := by
  have h : (condDistrib id H P) ∘ₘ (P.map H) = P := by
    rw [condDistrib_comp_map hH.aemeasurable aemeasurable_id, Measure.map_id]
  conv_lhs => rw [← h]
  exact Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable

theorem disint_ae {H : Ω → Z} (hH : Measurable H) {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) :
    ∀ᵐ z ∂P.map H, ∀ᵐ ω ∂(condDistrib id H P z), p ω := by
  have e : (condDistrib id H P) ∘ₘ (P.map H) = P := by
    rw [condDistrib_comp_map hH.aemeasurable aemeasurable_id, Measure.map_id]
  rw [← e] at h
  exact Measure.ae_ae_of_ae_bind (Kernel.aemeasurable _) h

theorem fib_map [StandardBorelSpace Y] [Nonempty Y] {F : Ω → X} {G : Ω → Y} (hF : Measurable F) (hG : Measurable G)
    {K : X → Measure Y} (h : Given P F G K) : ∀ᵐ x ∂P.map F, (condDistrib id F P x).map G = K x := by
  obtain ⟨κ, hκ, he, hm⟩ := N1_1.map_pair_eq_compProd h
  have h1 := condDistrib_ae_eq_of_measure_eq_compProd hF.aemeasurable hG.aemeasurable hm
  have h2 : condDistrib G F P =ᵐ[P.map F] (condDistrib id F P).map G := condDistrib_comp hF.aemeasurable aemeasurable_id hG
  filter_upwards [h1, h2, he] with x a b c
  rw [← c, ← a, b, Kernel.map_apply _ hG]

/-- **More conditions.** -/
theorem weaken [Nonempty Y] {F : Ω → X} {G : Ω → Y} {T : X → Z} {a : Ω → A} (hF : Measurable F) (hG : Measurable G) (hT : Measurable T)
    (ha : Measurable a) {K : X → Measure Y} (hY : ∀ᵐ z ∂P.map (T ∘ F), Given (condDistrib id (T ∘ F) P z) F G K) (h : Given P F G K)
    (hi : ∀ᵐ z ∂P.map (T ∘ F), IndepFun a (fun ω => (F ω, G ω)) (condDistrib id (T ∘ F) P z)) :
    Given P (fun ω => (F ω, a ω)) G (fun x => K x.1) := by
  have hFa : Measurable fun ω => (F ω, a ω) := hF.prodMk ha
  have hH : Measurable (T ∘ F) := hT.comp hF
  obtain ⟨κ, hκ, he, -⟩ := N1_1.map_pair_eq_compProd h
  have he' : ∀ᵐ x ∂P.map (fun ω => (F ω, a ω)), κ x.1 = K x.1 := by
    have h1 : (P.map fun ω => (F ω, a ω)).map Prod.fst = P.map F := by rw [Measure.map_map measurable_fst hFa]; rfl
    exact ae_of_ae_map measurable_fst.aemeasurable (h1 ▸ he)
  have heP : ∀ᵐ ω ∂P, κ (F ω) = K (F ω) := ae_of_ae_map hF.aemeasurable he
  have hz := disint_ae hH heP
  refine N14_1.given_kernel_congr (K := fun x => κ x.1) ⟨hFa.aemeasurable, hG.aemeasurable,
    (κ.measurable.comp measurable_fst).aemeasurable, ae_of_all _ fun x => inferInstance, fun S B hS hB => ?_⟩ he'
  have hmB : Measurable fun ω => κ (F ω) B := (κ.measurable_coe hB).comp hF
  have hμ : ((P.restrict (G ⁻¹' B)).map fun ω => (F ω, a ω)) = (P.withDensity fun ω => κ (F ω) B).map fun ω => (F ω, a ω) := by
    have hfin : IsFiniteMeasure (P.withDensity fun ω => κ (F ω) B) :=
      isFiniteMeasure_withDensity ((lintegral_mono fun ω => prob_le_one).trans_lt (by simp [measure_lt_top])).ne
    refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨C, hC, D, hD, rfl⟩
      change MeasurableSet C at hC; change MeasurableSet D at hD
      have hCD : MeasurableSet (F ⁻¹' C ∩ a ⁻¹' D) := (hF hC).inter (ha hD)
      have e0 : (fun ω => (F ω, a ω)) ⁻¹' C ×ˢ D = F ⁻¹' C ∩ a ⁻¹' D := rfl
      rw [Measure.map_apply hFa (hC.prod hD), Measure.map_apply hFa (hC.prod hD), e0, Measure.restrict_apply hCD,
        withDensity_apply _ hCD, ← lintegral_indicator_one (hCD.inter (hG hB)), ← lintegral_indicator hCD,
        disint hH (measurable_one.indicator (hCD.inter (hG hB))), disint hH (hmB.indicator hCD)]
      refine lintegral_congr_ae ?_
      filter_upwards [hi, hY, hz] with z iz gz ez
      have m1 : Measurable ((D.indicator (1 : A → ℝ≥0∞))) := measurable_one.indicator hD
      have m2 : Measurable (fun q : X × Y => C.indicator (fun x => κ x B) q.1) :=
        ((κ.measurable_coe hB).indicator hC).comp measurable_fst
      have l1 : ∫⁻ ω, (F ⁻¹' C ∩ a ⁻¹' D ∩ G ⁻¹' B).indicator 1 ω ∂(condDistrib id (T ∘ F) P z)
          = condDistrib id (T ∘ F) P z (a ⁻¹' D) * condDistrib id (T ∘ F) P z {ω | F ω ∈ C ∧ G ω ∈ B} := by
        rw [lintegral_indicator_one (hCD.inter (hG hB))]
        refine Eq.trans ?_ (iz.measure_inter_preimage_eq_mul D (C ×ˢ B) hD (hC.prod hB))
        congr 1; ext ω; simp only [mem_inter_iff, mem_preimage, mem_prod]; tauto
      have l2 : ∫⁻ ω, (F ⁻¹' C ∩ a ⁻¹' D).indicator (fun ω => κ (F ω) B) ω ∂(condDistrib id (T ∘ F) P z)
          = condDistrib id (T ∘ F) P z (a ⁻¹' D) * ∫⁻ ω, (F ⁻¹' C).indicator (fun ω => κ (F ω) B) ω ∂(condDistrib id (T ∘ F) P z) := by
        rw [← lintegral_indicator_one (ha hD)]
        have := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (m1.comp ha) (m2.comp (hF.prodMk hG)) (iz.comp m1 m2)
        refine Eq.trans (lintegral_congr fun ω => ?_) this
        by_cases h1 : F ω ∈ C <;> by_cases h2 : a ω ∈ D <;> simp [h1, h2, indicator]
      rw [l1, l2, gz.2.2.2.2 C B hC hB, lintegral_indicator (hF hC)]
      congr 1
      exact lintegral_congr_ae (ae_restrict_of_ae (ez.mono fun ω h => by simp only [h]))
    · rw [Measure.map_apply hFa .univ, Measure.map_apply hFa .univ, preimage_univ, Measure.restrict_apply .univ, univ_inter,
        withDensity_apply _ .univ, Measure.restrict_univ]
      have := h.2.2.2.2 univ B .univ hB
      simp only [mem_univ, true_and, preimage_univ, Measure.restrict_univ] at this
      exact this.trans (lintegral_congr_ae (heP.mono fun ω h => by simp only [h]))
  have := congrArg (fun m => m S) hμ
  rw [Measure.map_apply hFa hS, Measure.map_apply hFa hS, Measure.restrict_apply (hFa hS), withDensity_apply _ (hFa hS)] at this
  exact this

end IGBlueprint.Lib.N14_4FinStk
