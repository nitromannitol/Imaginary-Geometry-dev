import IGBlueprint.Lib.N14_1Given
import IGBlueprint.Lib.N1_1Cond

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N14_4

open IGBlueprint

variable {Ω Ω' X Y : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace X] [MeasurableSpace Y]

/-- A marginal and an almost everywhere specified conditional law determine the joint law. -/
theorem map_pair_eq_of_given [Nonempty Y] {P : Measure Ω} {Q : Measure Ω'}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {F : Ω → X} {G : Ω → Y}
    {F' : Ω' → X} {G' : Ω' → Y} {K : X → Measure Y}
    (hP : Given P F G K) (hQ : Given Q F' G' K) (hmap : P.map F = Q.map F') :
    P.map (fun ω => (F ω, G ω)) = Q.map (fun ω => (F' ω, G' ω)) := by
  obtain ⟨κ, hκ, hκK, hκeq⟩ := N1_1.map_pair_eq_compProd hP
  obtain ⟨η, hη, hηK, hηeq⟩ := N1_1.map_pair_eq_compProd hQ
  letI := hκ
  letI := hη
  rw [hmap] at hκK hκeq
  have h : κ =ᵐ[Q.map F'] η := by
    filter_upwards [hκK, hηK] with x hx hy
    exact hx.trans hy.symm
  rw [hκeq, hηeq, Measure.compProd_congr h]

/-- The composition product has the chosen Markov kernel as its conditional law. -/
theorem given_compProd (μ : Measure X) [SFinite μ] (κ : Kernel X Y) [IsMarkovKernel κ] :
    Given (μ ⊗ₘ κ) Prod.fst Prod.snd κ := by
  refine ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, κ.measurable.aemeasurable,
    Eventually.of_forall fun _ => inferInstance, fun A B hA hB => ?_⟩
  change (μ ⊗ₘ κ) (A ×ˢ B) = ∫⁻ p in Prod.fst ⁻¹' A, κ p.1 B ∂(μ ⊗ₘ κ)
  rw [Measure.compProd_apply_prod hA hB, ← setLIntegral_map hA (κ.measurable_coe hB) measurable_fst]
  change _ = ∫⁻ x in A, κ x B ∂(μ ⊗ₘ κ).fst
  rw [Measure.fst_compProd]

/-- Gluing a path to a finite marginal using an almost everywhere probability-valued kernel
produces one joint law with the required marginal and conditioning. -/
theorem existsUnique_pair_given [Nonempty Y] (μ : Measure X) [IsFiniteMeasure μ]
    {K : X → Measure Y} (hK : AEMeasurable K μ) (hprob : ∀ᵐ x ∂μ, IsProbabilityMeasure (K x)) :
    ∃! P : Measure (X × Y), P.map Prod.fst = μ ∧ Given P Prod.fst Prod.snd K := by
  obtain ⟨κ, hκ, hκK⟩ := N1_1.exists_markov_version hK hprob
  letI := hκ
  have hμ : (μ ⊗ₘ κ).map Prod.fst = μ := Measure.fst_compProd μ κ
  have hG := N14_1.given_kernel_congr (given_compProd μ κ) (hμ.symm ▸ hκK)
  refine ⟨μ ⊗ₘ κ, ⟨hμ, hG⟩, ?_⟩
  rintro P ⟨hP, hPG⟩
  haveI : IsFiniteMeasure P := ⟨by
    have h : P.map Prod.fst univ = P univ := by simp [Measure.map_apply measurable_fst]
    rw [← h, hP]
    exact measure_lt_top μ univ⟩
  simpa using map_pair_eq_of_given hPG hG (hP.trans hμ.symm)

end IGBlueprint.Lib.N14_4
