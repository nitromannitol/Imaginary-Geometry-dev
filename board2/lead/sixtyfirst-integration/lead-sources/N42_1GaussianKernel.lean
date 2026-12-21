import IGBlueprint.Lib.N21_2ConditionalGaussianAll
import IGBlueprint.Lib.N2_2Ref4
import IGBlueprint.Lib.N2_2PTest
import InteractingSLE.GFF.LocalSets.MarkovNesting

/-! The full conditional scalar Gaussian law is obtained simultaneously
for every test from the countable coordinate family. The resulting
conditional field is an actual Gaussian process on all ambient tests. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open scoped NNReal ENNReal RealInnerProductSpace Classical

namespace IGBlueprint.Lib.N42_1GaussianKernel

open QuantumZipper InteractingSLE.LocalSets N2_2Integrand QuantumZipper.Thm11Asm

/-- Continuity of the Green variance in any surviving open domain follows
from the dominating half-plane Green norm. -/
theorem tendsto_cov {O : Set ℂ} (hO : IsOpen O) (hOH : O ⊆ H)
    (hbase : ∀ {ψ : ℕ → HTest}, Tendsto ψ atTop (𝓝 0) →
      Tendsto (fun n => greenCov H (ψ n) (ψ n)) atTop (𝓝 0))
    {φ : HTest} {ψ : ℕ → HTest} (hψ : Tendsto ψ atTop (𝓝 φ)) :
    Tendsto (fun n => greenCov O (ψ n) (ψ n)) atTop (𝓝 (greenCov O φ φ)) := by
  let L := covL hO hOH
  have hL (f g : HTest) : greenCov O f g = ⟪L f,L g⟫ := greenCov_eq_inner hO hOH f g
  have hd := hbase (show Tendsto (fun n => ψ n-φ) atTop (𝓝 0) from by simpa using hψ.sub_const φ)
  have hnorm : Tendsto (fun n => ‖L (ψ n-φ)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using hd.sqrt)
    rw [← Real.sqrt_sq (norm_nonneg _)]
    apply Real.sqrt_le_sqrt
    rw [← real_inner_self_eq_norm_sq,← hL]
    exact zeroGFFTestCov_mono hO QuantumZipper.isOpen_H hOH subset_rfl _
  have hl : Tendsto (fun n => L (ψ n)) atTop (𝓝 (L φ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [map_sub] using hnorm
  simpa only [hL] using hl.inner hl

/-- Density of the countable test combinations suffices for the full
Gaussian field law on an arbitrary open part of the half-plane. -/
theorem all_scalar_laws (ν : Measure HField) [IsProbabilityMeasure ν] (M : HField)
    {O : Set ℂ} (hO : IsOpen O) (hOH : O ⊆ H)
    (hbase : ∀ {ψ : ℕ → HTest}, Tendsto ψ atTop (𝓝 0) →
      Tendsto (fun n => greenCov H (ψ n) (ψ n)) atTop (𝓝 0))
    (h : ∀ c : CoordJ, ν.map (fun g => g (comb hWin c)) =
      gaussianReal (M (comb hWin c)) (greenCov O (comb hWin c) (comb hWin c)).toNNReal) :
    ∀ φ : HTest, ν.map (fun g => g φ) = gaussianReal (M φ) (greenCov O φ φ).toNNReal := by
  intro φ
  apply N21_2.gaussian_of_rational_chars (measurable_distOn_apply φ) _ _
    (zeroGFFTestCov_self_nonneg hO hOH φ)
  intro q
  obtain ⟨c,hc⟩ := N2_2Integrand.exists_comb_tendsto φ
  have hL : Tendsto (fun n=>∫ g : HField,cis ((q:ℝ)*g (comb hWin (c n)))∂ν)
      atTop (𝓝 (∫ g : HField,cis ((q:ℝ)*g φ)∂ν)) := by
    have hcont : Continuous cis := by unfold cis; fun_prop
    refine tendsto_integral_of_dominated_convergence (fun _=>1) (fun n=>?_) (integrable_const _)
      (fun n=>ae_of_all _ fun _=>(norm_cis _).le) (ae_of_all _ fun g=>?_ )
    · exact (hcont.measurable.comp ((measurable_distOn_apply _).const_mul _)).aestronglyMeasurable
    · exact (hcont.tendsto _).comp ((((g.continuous.tendsto φ).comp hc)).const_mul _)
  have hR : Tendsto (fun n=>charGaussian ((q:ℝ)*M (comb hWin (c n)))
      ((q:ℝ)^2*greenCov O (comb hWin (c n)) (comb hWin (c n)))) atTop
      (𝓝 (charGaussian ((q:ℝ)*M φ) ((q:ℝ)^2*greenCov O φ φ))) := by
    have hcont : Continuous (fun z : ℝ×ℝ=>charGaussian z.1 z.2) := by unfold charGaussian;fun_prop
    exact (hcont.tendsto _).comp (((((M.continuous.tendsto φ).comp hc)).const_mul _).prodMk_nhds
      ((tendsto_cov hO hOH hbase hc).const_mul _))
  exact tendsto_nhds_unique hL (hR.congr fun n=>
    (N21_2.gaussian_eval_char (zeroGFFTestCov_self_nonneg hO hOH _) (h (c n)) q).symm)

/-- A `GreenGiven` law yields a single full event on which the regular
conditional distribution has all the ambient scalar Gaussian laws. -/
theorem kernel_scalar_laws {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω → X} {F M : Ω → HField}
    (hR : Measurable R) (hF : AEMeasurable F P) {O : Ω → Set ℂ}
    (hO : ∀ᵐ ω ∂P, IsOpen (O ω) ∧ O ω ⊆ H)
    (hG : GreenGiven P (readSigma P R) F M O)
    (hbase : ∀ {ψ : ℕ → HTest}, Tendsto ψ atTop (𝓝 0) →
      Tendsto (fun n => greenCov H (ψ n) (ψ n)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ φ : HTest, (condDistrib F R P (R ω)).map (fun g => g φ) =
      gaussianReal (M ω φ) (greenCov (O ω) φ φ).toNNReal := by
  have hC (c : CoordJ) : ∀ᵐ ω ∂P, (condDistrib F R P (R ω)).map (fun g => g (comb hWin c)) =
      gaussianReal (M ω (comb hWin c)) (greenCov (O ω) (comb hWin c) (comb hWin c)).toNNReal := by
    let φ := comb hWin c
    have hChar (q : ℚ) : ∀ᵐ ω ∂P,
        (∫ g,cis ((q:ℝ)*g φ)∂condDistrib F R P (R ω))=
        charGaussian ((q:ℝ)*M ω φ) (greenCov (O ω) (↑((q:ℝ) • φ : HTest)) (↑((q:ℝ) • φ : HTest))) := by
      let f (g : HField) := cis (g ((q:ℝ) • φ))
      have hfm : Measurable f := (show Measurable cis from by unfold cis; fun_prop).comp (measurable_distOn_apply _)
      have he := (N21_2.condExp_readSigma_condDistrib hR hF hfm (fun _=>(norm_cis _).le)).symm.trans
        (hG.2.2 ((q:ℝ) • φ))
      filter_upwards [he] with ω hx
      simpa only [f,map_smul,smul_eq_mul,Function.comp_apply] using hx
    filter_upwards [ae_all_iff.2 hChar,hO] with ω hω ho
    apply N21_2.gaussian_of_rational_chars (measurable_distOn_apply φ) _ _ (zeroGFFTestCov_self_nonneg ho.1 ho.2 φ)
    intro q
    rw [hω q,greenCov_eq_inner ho.1 ho.2,map_smul,real_inner_smul_left,real_inner_smul_right,
      ← greenCov_eq_inner ho.1 ho.2]
    congr 1
    ring
  filter_upwards [ae_all_iff.2 hC,hO] with ω hω ho
  exact all_scalar_laws _ _ ho.1 ho.2 hbase hω

end IGBlueprint.Lib.N42_1GaussianKernel

#print axioms IGBlueprint.Lib.N42_1GaussianKernel.tendsto_cov
#print axioms IGBlueprint.Lib.N42_1GaussianKernel.all_scalar_laws
#print axioms IGBlueprint.Lib.N42_1GaussianKernel.kernel_scalar_laws
