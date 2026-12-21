import IGBlueprint.Lib.N42_1ComponentCutoff
import IGBlueprint.Lib.N42_1CharLimit
import IGBlueprint.Lib.N2_2Act
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! Upgrade the conditional scalar law on pairs of supported tests to
all ambient tests under the fixed prior Gaussian field law. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology LQGMetric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1ComponentExtend

open QuantumZipper N42_1ComponentCutoff N42_1CharLimit

set_option maxHeartbeats 2000000

variable {P : Measure HField} [IsProbabilityMeasure P] (M : HField) {O : Set ℂ}

/-- The centered evaluation has its exact Gaussian first and second
moments under the prior record's conditional law. -/
theorem centered_moments (hO : IsOpen O) (hOH : O ⊆ H)
    (h : ∀ φ : HTest, P.map (fun g => g φ) = gaussianReal (M φ) (greenCov O φ φ).toNNReal)
    (φ : HTest) :
    let X := fun g : HField => g φ-M φ
    MemLp X 2 P ∧ (∫ g,X g∂P)=0 ∧ (∫ g,(X g)^2∂P)=greenCov O φ φ := by
  intro X
  have hm : Measurable X := (measurable_distOn_apply φ).sub_const _
  have he : P.map X = gaussianReal 0 (greenCov O φ φ).toNNReal := by
    change P.map ((fun x : ℝ => x-M φ) ∘ fun g : HField => g φ)=_
    rw [← Measure.map_map (by fun_prop : Measurable fun x : ℝ => x-M φ) (measurable_distOn_apply φ),h,
      gaussianReal_map_sub_const,sub_self]
  have hg : HasGaussianLaw X P := by
    refine ⟨hm.aemeasurable,?_⟩
    rw [he]
    infer_instance
  have h0 : ∫ g,X g∂P=0 := by
    change (∫ g,id (X g)∂P)=0
    rw [← integral_map hm.aemeasurable stronglyMeasurable_id.aestronglyMeasurable,he]
    exact integral_id_gaussianReal
  have hv : Var[X;P] = greenCov O φ φ := by
    rw [← variance_id_map hm.aemeasurable,he,variance_id_gaussianReal,
      Real.coe_toNNReal _ (InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg hO hOH φ)]
  refine ⟨hg.memLp_two,h0,?_⟩
  rw [variance_eq_integral hm.aemeasurable,h0] at hv
  simpa only [sub_zero] using hv

/-- Green variance tending to zero implies L¹ convergence of centered
actual test evaluations, including across a previously removed trace. -/
theorem centered_L1 (hO : IsOpen O) (hOH : O ⊆ H)
    (h : ∀ φ : HTest, P.map (fun g => g φ) = gaussianReal (M φ) (greenCov O φ φ).toNNReal)
    {φ : ℕ → HTest} (hlim : Tendsto (fun n => greenCov O (φ n) (φ n)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ g,‖g (φ n)-M (φ n)‖ ∂P) atTop (𝓝 0) := by
  have hbound (n : ℕ) : (∫ g,‖g (φ n)-M (φ n)‖ ∂P) ≤ Real.sqrt (greenCov O (φ n) (φ n)) := by
    obtain ⟨h2,h0,hsq⟩ := centered_moments M hO hOH h (φ n)
    let f (g : HField) := g (φ n)-M (φ n)
    have hcs := N2_2Ito.sq_integral_mul_le (f := fun g => |f g|) (g := fun _ => (1 : ℝ))
      (by simpa [Real.norm_eq_abs] using h2.norm) (memLp_const _)
    simp only [mul_one,one_pow,integral_const,probReal_univ,smul_eq_mul,one_mul,sq_abs] at hcs
    have hpos : 0 ≤ ∫ g,|f g|∂P := integral_nonneg fun _ => abs_nonneg _
    rw [show (∫ g,f g ^ 2∂P)=greenCov O (φ n) (φ n) from hsq] at hcs
    change (∫ g,|f g|∂P) ≤ Real.sqrt (greenCov O (φ n) (φ n))
    exact Real.le_sqrt_of_sq_le hcs
  exact squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) hbound (by simpa using hlim.sqrt)

set_option maxHeartbeats 10000000 in
/-- The full conditional characteristic law over a refined record follows
from the law on all pairs of tests supported in the old active and
passive open pieces, with their exact Green covariance after the step. -/
theorem all_ambient_tests (C D : Window) (hCH : C ≤ hWin) (hDH : D ≤ hWin)
    (hdis : Disjoint (points C) (points D))
    (h : ∀ φ : HTest, P.map (fun g => g φ) =
      gaussianReal (M φ) (greenCov (points C∪points D) φ φ).toNNReal)
    {G : MeasurableSpace HField} {V : HField → Set ℂ}
    (hV : ∀ᵐ g ∂P, IsOpen (V g) ∧ V g ⊆ points C∪points D)
    (hpair : ∀ (a b : HTest), tsupport (a:ℂ→ℝ) ⊆ points C → tsupport (b:ℂ→ℝ) ⊆ points D →
      letI := DistOn.measurableSpace hWin
      P[fun g => cis (g (a+b)-M (a+b)) | G] =ᵐ[P] fun g =>
      charGaussian (P[fun g' => g' (a+b)-M (a+b)|G] g) (greenCov (V g) (a+b) (a+b))) :
    letI := DistOn.measurableSpace hWin
    ∀ φ : HTest, P[fun g => cis (g φ-M φ)|G] =ᵐ[P]
      fun g => charGaussian (P[fun g' => g' φ-M φ|G] g) (greenCov (V g) φ φ) := by
  letI := DistOn.measurableSpace hWin
  intro φ
  obtain ⟨a,b,ha,hb,hcut⟩ := exists_component_tests C D hCH hDH hdis φ
  have hO := C.isOpen.union D.isOpen
  have hOH := union_subset hCH hDH
  have hInt (ψ : HTest) : Integrable (fun g : HField => g ψ-M ψ) P :=
    (centered_moments M hO hOH h ψ).1.integrable one_le_two
  have hL := centered_L1 M hO hOH h (hcut _ hO subset_rfl).1
  have he (n : ℕ) (g : HField) : (g (a n+b n)-M (a n+b n))-(g φ-M φ) =
      g (a n+b n-φ)-M (a n+b n-φ) := by simp only [map_sub]; ring
  refine condExp_char_limit (P:=P) (G:=G) (hInt φ) (fun n => hInt (a n+b n)) ?_
    (hV.mono fun g hg => (hcut (V g) hg.1 hg.2).2) (fun n => hpair _ _ (ha n) (hb n))
  simpa only [he] using hL

end IGBlueprint.Lib.N42_1ComponentExtend

#print axioms IGBlueprint.Lib.N42_1ComponentExtend.centered_moments
#print axioms IGBlueprint.Lib.N42_1ComponentExtend.centered_L1
#print axioms IGBlueprint.Lib.N42_1ComponentExtend.all_ambient_tests
