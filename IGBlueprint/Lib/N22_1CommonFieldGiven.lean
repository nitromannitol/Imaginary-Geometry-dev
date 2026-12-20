import IGBlueprint.Lib.N22_1SigmaDisintegrate
import IGBlueprint.Lib.N22_1SigmaDisintegrate
import IGBlueprint.Lib.N22_1SharedGaussianIntensity

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib LQGMetric

/-- The scalar Gaussian comparison on every countable linear
combination test gives a single Borel field kernel on both experiments. -/
theorem exists_common_field_given {Ω Ξ H : Type}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace H]
    {P : Measure Ω} {Q : Measure Ξ}
    {U : Window} {A : Ω→H} {B : Ξ→H} (hA : Measurable A) (hB : Measurable B)
    [SigmaFinite (P.map A)] [SigmaFinite (Q.map B)]
    (hEq : Equivalent (P.map A) (Q.map B))
    {F : Ω→Fld U} {G : Ξ→Fld U} (hF : Measurable F) (hG : Measurable G)
    (hShared : ∀ c : CoordJ,∃ r : H→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given P A (fun ω=>F ω (comb U c)) (fun z=>gaussianReal (r z) v) ∧
      Given Q B (fun ω=>G ω (comb U c)) (fun z=>gaussianReal (r z) v)) :
    ∃ K : Kernel H (Fld U),∃ _ : IsMarkovKernel K,
      Given P A F K ∧ Given Q B G K := by
  obtain ⟨K,hK,hKG⟩ := exists_sigmaFinite_given (P:=P) hA hF
  obtain ⟨L,hL,hLG⟩ := exists_sigmaFinite_given (P:=Q) hB hG
  letI := hK
  letI := hL
  have h := shared_gaussian_kernel_sigmaFinite hA hB hEq hF hG K L hKG hLG hShared
  exact ⟨K,hK,hKG,N20_0.given_kernel_congr hLG h.symm⟩

end IGBlueprint.Lib.N22_1
