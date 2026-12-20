import IGBlueprint.Lib.N21_2KernelMean
import IGBlueprint.Lib.N22_1PlaneAmbientLaw
import IGBlueprint.Lib.N22_1GreenOfGiven

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_2 N25_2 LQGMetric InteractingSLE.GFF

/-- The deterministic target mean of a genuine Gaussian fiber equals
the Borel kernel mean. Pointwise equality on the countable linear
test combinations is enough to recover the full distribution. -/
theorem kernelMean_eq_of_gaussian_eval {H : Type} [MeasurableSpace H]
    {U : Window} (K : Kernel H (Fld U)) [IsMarkovKernel K] (z : H)
    (M : Fld U) (A : Set ℂ)
    (h : ∀ c : CoordJ,(K z).map (fun g=>g (comb U c))=
      gaussianReal (M (comb U c)) (greenCov A (comb U c) (comb U c)).toNNReal) :
    kernelMean U K z=M := by
  have he : (fun c : CoordJ=>∫ g,g (comb U c)∂K z)=pairJ U M := by
    funext c
    rw [←integral_map (measurable_distOn_apply (comb U c)).aemeasurable
      (show AEStronglyMeasurable (fun y : ℝ=>y) _ from continuous_id.aestronglyMeasurable),h c,integral_id_gaussianReal]
    rfl
  rw [kernelMean,he,pairJInv_pairJ]

/-- A conditional law whose pathwise certificates supply Gaussian
evaluation laws yields the actual frozen conditional characteristic
function, with a measurable distributional mean. -/
theorem greenGiven_of_pathwise_gaussian {Ω H : Type}
    [MeasurableSpace Ω] [MeasurableSpace H] {U : Window}
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω→H} {F : Ω→Fld U}
    (K : Kernel H (Fld U)) [IsMarkovKernel K] (hK : Given P R F K)
    (A : Ω→Set ℂ)
    (h : ∀ᵐ x∂P,∃ M : Fld U,∀ φ : Test U,
      0≤greenCov (A x) φ φ ∧
      (K (R x)).map (fun g=>g φ)=gaussianReal (M φ) (greenCov (A x) φ φ).toNNReal) :
    GreenGiven P (readSigma P R) F (fun x=>kernelMean U K (R x)) A := by
  have he : ∀ᵐ x∂P,∀ φ : Test U,
      0≤greenCov (A x) φ φ ∧
      (K (R x)).map (fun g=>g φ)=gaussianReal (kernelMean U K (R x) φ) (greenCov (A x) φ φ).toNNReal := by
    filter_upwards [h] with x hx
    obtain ⟨M,hM⟩ := hx
    have he := kernelMean_eq_of_gaussian_eval K (R x) M (A x) (fun c=>(hM (comb U c)).2)
    simpa only [he] using hM
  exact greenGiven_of_gaussian_given hK (measurable_kernelMean U K)
    (fun φ=>he.mono fun x hx=>(hx φ).2) (fun φ=>he.mono fun x hx=>(hx φ).1)

/-- Keep any deterministic property of the conditional mean while
recovering its actual Borel representative from the kernel. -/
theorem fiber_mean_property_ae {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    {U : Window} {P : Measure Ω} {R : Ω→H} (K : Kernel H (Fld U)) [IsMarkovKernel K]
    (A : Ω→Set ℂ) (C : Ω→Fld U→Prop)
    (h : ∀ᵐ x∂P,∃ M : Fld U,C x M ∧ ∀ φ : Test U,
      (K (R x)).map (fun g=>g φ)=gaussianReal (M φ) (greenCov (A x) φ φ).toNNReal) :
    ∀ᵐ x∂P,C x (kernelMean U K (R x)) := by
  filter_upwards [h] with x hx
  obtain ⟨M,hC,hM⟩ := hx
  rw [kernelMean_eq_of_gaussian_eval K (R x) M (A x) (fun c=>hM (comb U c))]
  exact hC

end IGBlueprint.Lib.N22_1
