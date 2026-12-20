import IGBlueprint.Lib.N22_1MixedMoments
import IGBlueprint.Lib.N21_3JointItoStop

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N22_1
open Semimart

/-- Conditional Gaussian first and mixed second moments identify all
bracket martingales up to the actual stopped clock. The covariance at
the initial observation may itself be random. -/
theorem stopped_mode_martingales {Ω ι : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    (Y : ι→Ω→ℝ) (hY : ∀ i,MemLp (Y i) 2 P)
    (M : ι→ℝ≥0→Ω→ℝ) (C : ι→ι→ℝ≥0→Ω→ℝ)
    (a : ι→ι→ℝ→Ω→ℝ)
    (hM : ∀ i,StronglyAdapted F (M i))
    (hMc : ∀ i j,StronglyAdapted F (fun t x=>M i t x*M j t x+C i j t x))
    (hC0 : ∀ i j,StronglyMeasurable[F 0] (C i j 0))
    (hC0i : ∀ i j,Integrable (C i j 0) P)
    (hMean : ∀ i t,P[Y i|F t]=ᵐ[P] M i t)
    (hSq : ∀ i t,P[fun x=>Y i x^2|F t]=ᵐ[P] fun x=>M i t x^2+C i i t x)
    (hSum : ∀ i j t,P[fun x=>(Y i x+Y j x)^2|F t]=ᵐ[P]
        fun x=>(M i t x+M j t x)^2+C i i t x+C j j t x+2*C i j t x)
    (hDrop : ∀ i j t x,C i j 0 x-C i j t x=Semimart.Ab a i j t x) :
    (∀ i,Martingale (M i) F P) ∧
    ∀ i j,Martingale (fun t x=>M i t x*M j t x-Semimart.Ab a i j t x) F P := by
  refine ⟨fun i=>(martingale_condExp (Y i) F P).congr (hM i) (hMean i),?_⟩
  intro i j
  have h := mixed_moment_martingale (hY i) (hY j) (M i) (M j) (C i i) (C j j) (C i j)
    (hMc i j) (hSq i) (hSq j) (hSum i j)
  have h0 := martingale_const_fun F P (hC0 i j) (hC0i i j)
  have he : (fun t x=>M i t x*M j t x-Semimart.Ab a i j t x)=
      (fun t x=>M i t x*M j t x+C i j t x-C i j 0 x) := by
    funext t x
    rw [←hDrop]
    ring
  rw [he]
  exact h.sub h0

end IGBlueprint.Lib.N22_1
