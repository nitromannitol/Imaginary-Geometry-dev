import IGBlueprint.Lib.N22_1GivenWeight
import IGBlueprint.Lib.N22_1GivenIntensity
import IGBlueprint.Lib.N22_1TiltMarginal

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_2

/-- Conditional Markov kernels with a sigma-finite observation marginal
are unique on that observation marginal. -/
theorem given_sigmaFinite_kernel_unique {Ω H Y : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {P : Measure Ω}
    {A : Ω→H} {F : Ω→Y} (hA : Measurable A) (hF : Measurable F)
    [SigmaFinite (P.map A)] (K L : Kernel H Y) [IsMarkovKernel K] [IsMarkovKernel L]
    (hK : Given P A F K) (hL : Given P A F L) : K=ᵐ[P.map A] L := by
  let μ := P.map A
  have h (n : ℕ) : K=ᵐ[μ.restrict (spanningSets μ n)] L := by
    let B := spanningSets μ n
    have hB := measurableSet_spanningSets μ n
    let d : H→ℝ≥0∞ := B.indicator 1
    have hd : Measurable d := measurable_const.indicator hB
    let Q := P.withDensity (d∘A)
    have hQmap : Q.map A=μ.restrict B := by
      rw [map_withDensity_read hA hd,withDensity_indicator_one hB]
    haveI : IsFiniteMeasure (Q.map A) := by
      rw [hQmap]
      exact ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]; exact measure_spanningSets_lt_top μ n⟩
    have hK' := given_weight_observation hA hF K hK hd
    have hL' := given_weight_observation hA hF L hL hd
    have he : Q.map A ⊗ₘ K=Q.map A ⊗ₘ L :=
      (given_sigmaFinite_pair hA hF hK').symm.trans (given_sigmaFinite_pair hA hF hL')
    exact hQmap ▸ Kernel.ae_eq_of_compProd_eq he
  have hAE := ae_all_iff.2 fun n=>(ae_restrict_iff' (measurableSet_spanningSets μ n)).1 (h n)
  filter_upwards [hAE] with x hx
  have hmem : x∈⋃ n,spanningSets μ n := by rw [iUnion_spanningSets];trivial
  obtain ⟨n,hn⟩ := mem_iUnion.1 hmem
  exact hx n hn

end IGBlueprint.Lib.N22_1
