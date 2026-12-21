import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.N22_1GaussianVectorMoments
import IGBlueprint.Lib.N22_1PlaneTwistStopped
import IGBlueprint.Lib.N22_1GivenIntensity

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint Semimart

/-- The full stopped Gaussian field kernel supplies the scalar and
polarized Gaussian evaluations required for the actual mode
martingales, including tests of nonzero mass. -/
theorem field_bracket_martingales {Ω ι H : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {R : ℝ≥0→Ω→H} (hR : ∀ t,Measurable (R t))
    (hF : ∀ t,F t=readSigma P (R t)) {G : Ω→PlaneField} (hG : Measurable G)
    (φ : ι→PlaneTest) (M : ι→ℝ≥0→Ω→ℝ) (V : ℝ≥0→Ω→Window)
    (a : ι→ι→ℝ→Ω→ℝ)
    (hV : ∀ t x,ZBAdmissible (V t x) ∧ (points (V t x)).Nonempty)
    (hM : ∀ i,StronglyAdapted F (M i))
    (hMC : ∀ i j,StronglyAdapted F (fun t x=>M i t x*M j t x+
      greenCov (points (V t x)) (φ i) (φ j)))
    (hC0 : ∀ i j,StronglyMeasurable[F 0] (fun x=>greenCov (points (V 0 x)) (φ i) (φ j)))
    (hC0i : ∀ i j,Integrable (fun x=>greenCov (points (V 0 x)) (φ i) (φ j)) P)
    (hKernel : ∀ t,∃ K : Kernel H PlaneField,∃ _ : IsMarkovKernel K,∃ N : H→PlaneField,
      Given P (R t) G K ∧
      (∀ ψ : PlaneTest,∀ᵐ x∂P,(K (R t x)).map (fun g=>g ψ)=gaussianReal (N (R t x) ψ)
        (greenCov (points (V t x)) ψ ψ).toNNReal) ∧
      ∀ i,∀ᵐ x∂P,N (R t x) (φ i)=M i t x)
    (hB : ∀ i,∃ D E : ℝ,0≤D ∧ 0≤E ∧
      ∀ᵐ x∂P,|M i 0 x|≤D ∧ greenCov (points (V 0 x)) (φ i) (φ i)≤E)
    (hDrop : ∀ i j t x,greenCov (points (V 0 x)) (φ i) (φ j)-
      greenCov (points (V t x)) (φ i) (φ j)=Semimart.Ab a i j t x) :
    (∀ i,Martingale (M i) F P) ∧
      ∀ i j,Martingale (fun t x=>M i t x*M j t x-Semimart.Ab a i j t x) F P := by
  let Y (i : ι) (x : Ω) := G x (φ i)
  let C (i j : ι) (t : ℝ≥0) (x : Ω) := greenCov (points (V t x)) (φ i) (φ j)
  have hPos (t : ℝ≥0) (x : Ω) (ψ : PlaneTest) : 0≤greenCov (points (V t x)) ψ ψ := by
    rw [plane_ambient_cov_eq_inner (hV t x).1]
    exact real_inner_self_nonneg
  have hCsum (i j : ι) (t : ℝ≥0) (x : Ω) :
      greenCov (points (V t x)) (φ i+φ j : PlaneTest) (φ i+φ j : PlaneTest)=
        C i i t x+C j j t x+2*C i j t x := by
    have h := plane_cov_linear_combination (hV t x).1 (hV t x).2 (φ i) (φ j) 1 1
    simp only [one_smul,one_pow,one_mul,mul_one] at h
    dsimp [C]
    linarith
  refine gaussian_vector_bracket_martingales hR hF Y M C a hM hMC hC0 hC0i
    (fun i t=>ae_of_all _ fun x=>hPos t x (φ i))
    (fun i j t=>ae_of_all _ fun x=>hCsum i j t x ▸ hPos t x (φ i+φ j)) ?_ ?_ hB hDrop
  · intro i t
    obtain ⟨K,hK,N,hGiven,hEval,hMean⟩ := hKernel t
    letI := hK
    let L := K.map (fun g=>g (φ i))
    have hLm : IsMarkovKernel L := Kernel.IsMarkovKernel.map _ (measurable_distOn_apply _)
    letI := hLm
    have hL := N20_0.given_kernel_congr (N29_2.given_comp_output hGiven (measurable_distOn_apply (φ i)))
      (ae_of_all _ fun z=>(Kernel.map_apply K (measurable_distOn_apply _) z).symm)
    refine ⟨L,hLm,hL,?_⟩
    filter_upwards [hEval (φ i),hMean i] with x hx hm
    rw [show L=K.map (fun g=>g (φ i)) from rfl,Kernel.map_apply _ (measurable_distOn_apply _),hx,hm]
  · intro i j t
    obtain ⟨K,hK,N,hGiven,hEval,hMean⟩ := hKernel t
    letI := hK
    let ψ := φ i+φ j
    let L := K.map (fun g=>g ψ)
    have hLm : IsMarkovKernel L := Kernel.IsMarkovKernel.map _ (measurable_distOn_apply _)
    letI := hLm
    have hL := N20_0.given_kernel_congr (N29_2.given_comp_output hGiven (measurable_distOn_apply ψ))
      (ae_of_all _ fun z=>(Kernel.map_apply K (measurable_distOn_apply _) z).symm)
    have he : (fun x=>G x ψ)=fun x=>Y i x+Y j x := by
      funext x
      dsimp [ψ,Y]
      rw [map_add]
    refine ⟨L,hLm,?_ ,?_⟩
    · exact he ▸ hL
    · filter_upwards [hEval ψ,hMean i,hMean j] with x hx hi hj
      rw [show L=K.map (fun g=>g ψ) from rfl,Kernel.map_apply _ (measurable_distOn_apply _),hx]
      dsimp [ψ]
      rw [map_add,hi,hj,hCsum i j t x]
      congr 2
      ring

end IGBlueprint.Lib.N22_1
