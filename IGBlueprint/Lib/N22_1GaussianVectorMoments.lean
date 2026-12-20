import IGBlueprint.Lib.N22_1CenterMoments
import IGBlueprint.Lib.N22_1CenterIntegrability
import IGBlueprint.Lib.N22_1StoppedItoMoments

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint Semimart

/-- A finite family of conditional Gaussian linear tests supplies all
mixed bracket martingales. Only the initial means and variances need
boundedness on the probability restriction. -/
theorem gaussian_vector_bracket_martingales {Ω ι X : Type} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {H : ℝ≥0→Ω→X} (hH : ∀ t,Measurable (H t))
    (hF : ∀ t,F t=readSigma P (H t))
    (Y : ι→Ω→ℝ) (M : ι→ℝ≥0→Ω→ℝ)
    (C : ι→ι→ℝ≥0→Ω→ℝ) (a : ι→ι→ℝ→Ω→ℝ)
    (hM : ∀ i,StronglyAdapted F (M i))
    (hMC : ∀ i j,StronglyAdapted F (fun t x=>M i t x*M j t x+C i j t x))
    (hC0 : ∀ i j,StronglyMeasurable[F 0] (C i j 0))
    (hC0i : ∀ i j,Integrable (C i j 0) P)
    (hC : ∀ i t,∀ᵐ x∂P,0≤C i i t x)
    (hCsum : ∀ i j t,∀ᵐ x∂P,0≤C i i t x+C j j t x+2*C i j t x)
    (hOne : ∀ i t,∃ K : Kernel X ℝ,∃ _ : IsMarkovKernel K,Given P (H t) (Y i) K ∧
      ∀ᵐ x∂P,K (H t x)=gaussianReal (M i t x) (C i i t x).toNNReal)
    (hTwo : ∀ i j t,∃ K : Kernel X ℝ,∃ _ : IsMarkovKernel K,
      Given P (H t) (fun x=>Y i x+Y j x) K ∧
      ∀ᵐ x∂P,K (H t x)=gaussianReal (M i t x+M j t x)
        (C i i t x+C j j t x+2*C i j t x).toNNReal)
    (hB : ∀ i,∃ D E : ℝ,0≤D ∧ 0≤E ∧
      ∀ᵐ x∂P,|M i 0 x|≤D ∧ C i i 0 x≤E)
    (hDrop : ∀ i j t x,C i j 0 x-C i j t x=Semimart.Ab a i j t x) :
    (∀ i,Martingale (M i) F P) ∧
      ∀ i j,Martingale (fun t x=>M i t x*M j t x-Semimart.Ab a i j t x) F P := by
  have hY (i : ι) : MemLp (Y i) 2 P := by
    obtain ⟨K,hK,hGiven,hGauss⟩ := hOne i 0
    letI := hK
    obtain ⟨D,E,hD,hE,hB⟩ := hB i
    apply memLp_of_bounded_gaussian_given (hH 0) K hGiven hD hE hGauss
    filter_upwards [hB,hC i 0] with x hx hc
    rw [Real.coe_toNNReal _ hc]
    exact hx
  have hm (i : ι) (t : ℝ≥0) : P[Y i|F t]=ᵐ[P] M i t ∧
      P[fun x=>Y i x^2|F t]=ᵐ[P] fun x=>M i t x^2+C i i t x := by
    obtain ⟨K,hK,hGiven,hGauss⟩ := hOne i t
    letI := hK
    obtain ⟨h₁,h₂⟩ := given_gaussian_moments (hH t) (hY i) K hGiven hGauss
    rw [hF t]
    refine ⟨h₁,h₂.trans ?_⟩
    filter_upwards [hC i t] with x hx
    rw [Real.coe_toNNReal _ hx]
  have hsum (i j : ι) (t : ℝ≥0) :
      P[fun x=>(Y i x+Y j x)^2|F t]=ᵐ[P]
        fun x=>(M i t x+M j t x)^2+C i i t x+C j j t x+2*C i j t x := by
    obtain ⟨K,hK,hGiven,hGauss⟩ := hTwo i j t
    letI := hK
    have hYij : MemLp (fun x=>Y i x+Y j x) 2 P := (hY i).add (hY j)
    have h := (given_gaussian_moments (hH t) hYij K hGiven hGauss).2
    rw [hF t]
    refine h.trans ?_
    filter_upwards [hCsum i j t] with x hx
    rw [Real.coe_toNNReal _ hx]
    ring
  exact stopped_mode_martingales Y hY M C a hM hMC hC0 hC0i
    (fun i t=>(hm i t).1) (fun i t=>(hm i t).2) hsum hDrop

end IGBlueprint.Lib.N22_1
