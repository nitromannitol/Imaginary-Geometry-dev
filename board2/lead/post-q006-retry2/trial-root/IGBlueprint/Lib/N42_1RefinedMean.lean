import IGBlueprint.Lib.N42_1GaussianKernel
import IGBlueprint.Lib.N21_2KernelMean
import IGBlueprint.Lib.N21_2GivenChar
import IGBlueprint.Lib.N21_2ConditionalGaussianAll

/-! A refined observation whose scalar conditional characteristics are
Gaussian supplies one jointly measurable distributional mean. The
pre-existing field mean is retained when reading centered evaluations. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric
open scoped NNReal ENNReal RealInnerProductSpace Classical

namespace IGBlueprint.Lib.N42_1RefinedMean

open InteractingSLE.LocalSets N21_2 N42_1GaussianKernel N2_2Integrand

variable {P : Measure HField} [IsProbabilityMeasure P]
  {R : Type} [MeasurableSpace R] {Z : HField → R} (hZ : Measurable Z)
  (M : HField) {V : HField → Set ℂ}

include hZ

set_option maxHeartbeats 2000000

/-- The actual standard Borel conditional distribution of the ambient
field, read at the new observation, has the specified scalar Gaussian law. -/
theorem scalar_of_centered
    (hV : ∀ᵐ g ∂P, IsOpen (V g) ∧ V g ⊆ H)
    (hχ : ∀ φ : HTest, P[fun g => cis (g φ-M φ)|observed Z] =ᵐ[P]
      fun g => charGaussian (P[fun g' => g' φ-M φ|observed Z] g) (greenCov (V g) φ φ))
    (φ : HTest) :
    ∀ᵐ g ∂P, (condDistrib id Z P (Z g)).map (fun f => f φ) =
      gaussianReal (M φ + P[fun f => f φ-M φ|observed Z] g) (greenCov (V g) φ φ).toNNReal := by
  have hQ (a : ℚ) : ∀ᵐ g ∂P,
      (∫ f,cis ((a:ℝ)*f φ) ∂condDistrib id Z P (Z g)) =
        charGaussian ((a:ℝ)*(M φ + P[fun f => f φ-M φ|observed Z] g))
          ((a:ℝ)^2*greenCov (V g) φ φ) := by
    let c := (a:ℝ)
    let f (g : HField) := cis (g (c • φ)-M (c • φ))
    have hf : Measurable f := (show Continuous cis by unfold cis; fun_prop).measurable.comp
      ((measurable_distOn_apply _).sub_const _)
    have hfi : Integrable f P := (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun _ => (norm_cis _).le)
    have he := condExp_ae_eq_integral_condDistrib hZ (measurable_id.aemeasurable (μ:=P)) hf.stronglyMeasurable hfi
    have hscale : (fun g : HField => g (c • φ)-M (c • φ)) = c • (fun g => g φ-M φ) := by
      funext g
      simp only [map_smul,smul_eq_mul,Pi.smul_apply]
      ring
    have hmean := condExp_smul (μ:=P) c (fun g : HField => g φ-M φ) (observed Z)
    filter_upwards [he,hχ (c • φ),hmean,hV] with g he hc hm ho
    have hcov : greenCov (V g) (↑(c • φ : HTest)) (↑(c • φ : HTest)) =
        c^2*greenCov (V g) φ φ := by
      rw [greenCov_eq_inner ho.1 ho.2,map_smul,real_inner_smul_left,real_inner_smul_right,
        ← greenCov_eq_inner ho.1 ho.2]
      ring
    have hfac (x : HField) : cis (c*x φ) = cis (c*M φ)*f x := by
      unfold f cis
      rw [←Complex.exp_add]
      congr 1
      simp only [map_smul,smul_eq_mul]
      push_cast
      ring
    change (∫ x,cis (c*x φ)∂condDistrib id Z P (Z g))=_
    rw [show (fun x : HField => cis (c*x φ)) = (fun x => cis (c*M φ)*f x) from funext hfac]
    rw [integral_const_mul,← he]
    change P[fun x => cis (x (c • φ)-M (c • φ))|observed Z] g = _ at hc
    rw [hscale,hm,Pi.smul_apply,smul_eq_mul,hcov] at hc
    change cis (c*M φ)*P[fun x => cis (x (c • φ)-M (c • φ))|observed Z] g=_
    rw [hc]
    have hswap : (fun g : HField => -M φ+g φ)=(fun g=>g φ-M φ) := by funext g; ring
    unfold cis charGaussian
    rw [← Complex.exp_add]
    congr 1
    push_cast
    dsimp [c]
    try rw [hswap]
    ring
  filter_upwards [ae_all_iff.2 hQ,hV] with g hg hv
  exact gaussian_of_rational_chars (measurable_distOn_apply φ) _ _
    (zeroGFFTestCov_self_nonneg hv.1 hv.2 φ) hg

/-- The one Borel distributional mean of the refined kernel reproduces
the conditional mean of all scalar evaluations. -/
theorem mean_of_centered
    (hV : ∀ᵐ g ∂P, IsOpen (V g) ∧ V g ⊆ H)
    (hχ : ∀ φ : HTest, P[fun g => cis (g φ-M φ)|observed Z] =ᵐ[P]
      fun g => charGaussian (P[fun g' => g' φ-M φ|observed Z] g) (greenCov (V g) φ φ))
    (φ : HTest) :
    ∀ᵐ g ∂P, kernelMean hWin (condDistrib id Z P) (Z g) φ =
      M φ + P[fun f => f φ-M φ|observed Z] g := by
  have hS (ψ : HTest) := scalar_of_centered hZ M hV hχ ψ
  obtain ⟨c,hc⟩ := exists_comb_tendsto_all φ
  filter_upwards [ae_all_iff.2 fun j : CoordJ => hS (comb hWin j),
    ae_all_iff.2 fun n => hS (comb hWin (c n)-φ),hS φ] with g hC hD hφ
  exact kernelMean_test (fun j => ⟨_,_,hC j⟩) φ hφ c hc (fun n => ⟨_,_,hD n⟩)

/-- All fiberwise scalar laws hold on one common event. -/
theorem all_of_centered
    (hV : ∀ᵐ g ∂P, IsOpen (V g) ∧ V g ⊆ H)
    (hχ : ∀ φ : HTest, P[fun g => cis (g φ-M φ)|observed Z] =ᵐ[P]
      fun g => charGaussian (P[fun g' => g' φ-M φ|observed Z] g) (greenCov (V g) φ φ))
    (hbase : ∀ {ψ : ℕ → HTest}, Tendsto ψ atTop (𝓝 0) →
      Tendsto (fun n => greenCov H (ψ n) (ψ n)) atTop (𝓝 0)) :
    ∀ᵐ g ∂P, ∀ φ : HTest, (condDistrib id Z P (Z g)).map (fun f => f φ) =
      gaussianReal (kernelMean hWin (condDistrib id Z P) (Z g) φ) (greenCov (V g) φ φ).toNNReal := by
  have hS (j : CoordJ) := scalar_of_centered hZ M hV hχ (comb hWin j)
  have hM (j : CoordJ) := mean_of_centered hZ M hV hχ (comb hWin j)
  filter_upwards [ae_all_iff.2 hS,ae_all_iff.2 hM,hV] with g hS hM hv
  apply all_scalar_laws _ _ hv.1 hv.2 hbase
  intro j
  rw [hM j]
  exact hS j

end IGBlueprint.Lib.N42_1RefinedMean

#print axioms IGBlueprint.Lib.N42_1RefinedMean.scalar_of_centered
#print axioms IGBlueprint.Lib.N42_1RefinedMean.mean_of_centered
#print axioms IGBlueprint.Lib.N42_1RefinedMean.all_of_centered
