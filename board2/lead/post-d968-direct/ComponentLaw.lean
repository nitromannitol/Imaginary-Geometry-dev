import IGBlueprint.Lib.N4_1PairFieldCutLinear
import IGBlueprint.Lib.N4_1NoiseHalfL2
import IGBlueprint.Lib.N2_2PTest
import IGBlueprint.Lib.N42_1CharLimit
import IGBlueprint.Lib.N2_2Act
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import IGBlueprint.Lib.N42_1CovSplit
import IGBlueprint.Lib.N42_1IndependentPart
import IGBlueprint.Lib.N42_1GaussianProcess
import IGBlueprint.Lib.N42_1GaussianKernel
import IGBlueprint.Lib.N21_2KernelMean
import IGBlueprint.Lib.N21_2GivenChar
import IGBlueprint.Lib.N21_2ConditionalGaussianAll
import IGBlueprint.Lib.N42_1HarmonicLimit
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N25_2TestIntegrable
import IGBlueprint.Lib.N4_5K
import InteractingSLE.Spec.Sec5.Aux61GHistHarmonic
import Mathlib.Probability.ConditionalExpectation


/-! Approximation of an arbitrary ambient test by tests in two disjoint
open old components. The Green norm converges in every open surviving
subdomain, including those chosen after the next active exploration. -/

set_option autoImplicit false
noncomputable section

open Filter Set Topology MeasureTheory
open scoped RealInnerProductSpace

namespace IGBlueprint.Lib.N42_1ComponentCutoff

open N4_1 N2_2Integrand InteractingSLE.LocalSets InteractingSLE.LocalExt

/-- Simultaneous component cutoffs in the full old Green energy and in
all smaller open sets. The original compact support supplies one bound. -/
theorem exists_component_tests (C D : Window) (hCH : C ≤ hWin) (hDH : D ≤ hWin)
    (hdis : Disjoint (points C) (points D)) (φ : HTest) :
    ∃ a b : ℕ → HTest, (∀ n, tsupport (a n : ℂ → ℝ) ⊆ points C) ∧
      (∀ n, tsupport (b n : ℂ → ℝ) ⊆ points D) ∧
      ∀ V : Set ℂ, IsOpen V → V ⊆ points C ∪ points D →
        Tendsto (fun n => greenCov V (a n+b n-φ) (a n+b n-φ)) atTop (𝓝 0) ∧
        Tendsto (fun n => greenCov V (a n+b n) (a n+b n)) atTop (𝓝 (greenCov V φ φ)) := by
  obtain ⟨χ,hχ,hχone⟩ := exists_active_cutoffs C
  obtain ⟨ψ,hψ,hψone⟩ := exists_active_cutoffs D
  let a (n : ℕ) := activeCut (χ n) φ
  let b (n : ℕ) := activeCut (ψ n) φ
  refine ⟨a,b,fun n => activeCut_support (χ n) φ,fun n => activeCut_support (ψ n) φ,?_⟩
  intro V hV hVsub
  have hVH : V ⊆ H := hVsub.trans (union_subset hCH hDH)
  obtain ⟨L,hL⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  let d (n : ℕ) := a n+b n-φ
  have hs (n : ℕ) : tsupport (d n : ℂ → ℝ) ⊆ tsupport (φ : ℂ → ℝ) := by
    apply (tsupport_sub _ _).trans
    apply union_subset ((tsupport_add _ _).trans (union_subset ?_ ?_)) subset_rfl
    · exact tsupport_mul_subset_right
    · exact tsupport_mul_subset_right
  have hba (n : ℕ) (z : ℂ) : |d n z| ≤ |φ z| := by
    have hχ0 : 0 ≤ χ n z := (hχ n z).1
    have hχ1 : χ n z ≤ 1 := (hχ n z).2
    have hψ0 : 0 ≤ ψ n z := (hψ n z).1
    have hψ1 : ψ n z ≤ 1 := (hψ n z).2
    have hsum : χ n z + ψ n z ≤ 1 := by
      by_cases hz : z ∈ points C
      · have hz' : z ∉ points D := fun hd => Set.disjoint_left.1 hdis hz hd
        have he : ψ n z=0 := image_eq_zero_of_notMem_tsupport fun hs => hz' ((ψ n).tsupport_subset hs)
        simpa [he] using hχ1
      · have he : χ n z=0 := image_eq_zero_of_notMem_tsupport fun hs => hz ((χ n).tsupport_subset hs)
        simpa [he] using hψ1
    change |χ n z * φ z + ψ n z * φ z - φ z| ≤ |φ z|
    rw [show χ n z * φ z + ψ n z * φ z - φ z = (χ n z+ψ n z-1)*φ z by ring,abs_mul]
    apply mul_le_of_le_one_left (abs_nonneg _)
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hlim (z : ℂ) (hz : z ∈ V) : Tendsto (fun n => d n z) atTop (𝓝 0) := by
    rcases hVsub hz with hz | hz
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hχone z hz] with n hn
      have he : ψ n z = 0 := image_eq_zero_of_notMem_tsupport fun hs =>
        Set.disjoint_left.1 hdis hz ((ψ n).tsupport_subset hs)
      change 0 = χ n z*φ z+ψ n z*φ z-φ z
      simp [hn,he]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hψone z hz] with n hn
      have he : χ n z = 0 := image_eq_zero_of_notMem_tsupport fun hs =>
        Set.disjoint_left.1 hdis ((χ n).tsupport_subset hs) hz
      change 0 = χ n z*φ z+ψ n z*φ z-φ z
      simp [hn,he]
  have hcov := greenCov_halfplane_cutoff_limit hV hVH φ.hasCompactSupport.isCompact hs
    (fun n z _ => (hba n z).trans (by simpa [Real.norm_eq_abs] using hL z)) (fun z hz => hlim z hz.2)
  have hcov' : Tendsto (fun n => ‖covL hV hVH (a n+b n)-covL hV hVH φ‖^2) atTop (𝓝 0) := by
    simpa only [d,greenCov_eq_inner hV hVH,real_inner_self_eq_norm_sq,map_sub] using hcov
  have hnorm := hcov'.sqrt
  rw [Real.sqrt_zero] at hnorm
  simp_rw [Real.sqrt_sq (norm_nonneg _)] at hnorm
  have hconv := (tendsto_iff_norm_sub_tendsto_zero.2 hnorm :
    Tendsto (fun n => covL hV hVH (a n+b n)) atTop (𝓝 (covL hV hVH φ)))
  exact ⟨hcov,by simpa only [greenCov_eq_inner hV hVH] using hconv.inner (𝕜 := ℝ) hconv⟩

end IGBlueprint.Lib.N42_1ComponentCutoff

#print axioms IGBlueprint.Lib.N42_1ComponentCutoff.exists_component_tests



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

/-- The full conditional characteristic law over a refined record follows
from the law on all pairs of tests supported in the old active and
passive open pieces, with their exact Green covariance after the step. -/
set_option maxHeartbeats 4000000 in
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



/-! Conditional law after an active-only observation under a fixed
prior Gaussian field law. The passive component retains the same
independent centered field, with its original Green covariance. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open scoped NNReal ENNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N42_1ComponentPair

open N42_1ComponentExtend N42_1CovSplit N42_1IndependentPart N42_1GaussianProcess
open N2_2Integrand QuantumZipper InteractingSLE.LocalExt

/-- The variance of a pair of component-supported tests splits in the
new surviving open set, even when the active test crosses the new trace. -/
theorem pair_covariance {C D C' : Set ℂ} (hC' : IsOpen C') (hD : IsOpen D)
    (hC'C : C' ⊆ C) (hCH : C ⊆ H) (hDH : D ⊆ H) (hdis : Disjoint C D)
    {a b : HTest} (ha : tsupport (a:ℂ→ℝ) ⊆ C) (hb : tsupport (b:ℂ→ℝ) ⊆ D) :
    greenCov (C'∪D) (a+b) (a+b) = greenCov C' a a + greenCov D b b := by
  have hC'H := hC'C.trans hCH
  have h₁ : Disjoint C' (tsupport (b:ℂ→ℝ)) := hdis.mono hC'C hb
  have h₂ : Disjoint D (tsupport (a:ℂ→ℝ)) := hdis.symm.mono_right ha
  have hz₁ := greenCov_off_right a b h₁
  have hz₂ := greenCov_off_right b b h₁
  have hz₃ := greenCov_off_right b a h₂
  have hz₄ := greenCov_off_right a a h₂
  change greenCov (C'∪D) (↑(a+b : HTest)) (↑(a+b : HTest)) = _
  rw [greenCov_union hC' hD hC'H hDH (hdis.mono_left hC'C)]
  simp only [zeroGFFTestCov_add_left hC' hC'H,zeroGFFTestCov_add_right hC' hC'H,
    zeroGFFTestCov_add_left hD hDH,zeroGFFTestCov_add_right hD hDH]
  rw [zeroGFFTestCov_comm hC' hC'H b a,zeroGFFTestCov_comm hD hDH a b]
  unfold greenCov at hz₁ hz₂ hz₃ hz₄ ⊢
  rw [hz₁,hz₂,hz₃,hz₄]
  ring

variable {P : Measure HField} [IsProbabilityMeasure P] (M : HField)

/-- Conditional Gaussian characters for all ambient tests after revealing
an active-only observation. The active supported tests use the exact
conditional law of the new physical trace, while the passive noise is
independent of the full active field and changes neither its mean nor its variance. -/
theorem all_ambient_after_active (C D : Window) (hCH : C ≤ hWin) (hDH : D ≤ hWin)
    (hdis : Disjoint (points C) (points D))
    (h : ∀ φ : HTest, P.map (fun g => g φ) =
      gaussianReal (M φ) (greenCov (points C∪points D) φ φ).toNNReal)
    {G : MeasurableSpace HField} (hG : G ≤ observed (restrictField (U:=hWin) C))
    {V : HField → Set ℂ} (hV : ∀ᵐ g ∂P, IsOpen (V g) ∧ V g ⊆ points C)
    (hactive : ∀ a : HTest, tsupport (a:ℂ→ℝ) ⊆ points C →
      letI := DistOn.measurableSpace hWin
      P[fun g => cis (g a-M a)|G] =ᵐ[P]
        fun g => charGaussian (P[fun g' => g' a-M a|G] g) (greenCov (V g) a a)) :
    letI := DistOn.measurableSpace hWin
    ∀ φ : HTest, P[fun g => cis (g φ-M φ)|G] =ᵐ[P]
      fun g => charGaussian (P[fun g' => g' φ-M φ|G] g) (greenCov (V g∪points D) φ φ) := by
  letI := DistOn.measurableSpace hWin
  have hOldO := C.isOpen.union D.isOpen
  have hOldH := union_subset hCH hDH
  refine all_ambient_tests M C D hCH hDH hdis h
    (hV.mono fun _ hg => ⟨hg.1.union D.isOpen,union_subset_union hg.2 subset_rfl⟩) ?_
  intro a b ha hb
  let A := observed (restrictField (U:=hWin) C)
  let X (g : HField) := g a-M a
  let Y (g : HField) := g b-M b
  let B := observed Y
  have hAm : A ≤ (DistOn.measurableSpace hWin) := (N25_2.measurable_restrictField hCH).comap_le
  have hYm : @Measurable HField ℝ (DistOn.measurableSpace hWin) _ Y := (measurable_distOn_apply b).sub_const _
  let a' : Test C := ⟨a,a.contDiff,a.hasCompactSupport,ha⟩
  have hXeq : X = (fun T : Fld C => T a'-M a) ∘ restrictField C := by
    funext g
    change g a-M a = restrictField C g a'-M a
    rw [N25_2.restrictField_eq hCH,InteractingSLE.GFF.restrictDist_apply]
    have he : InteractingSLE.GFF.testIncl C hWin a' = a := by
      ext z
      exact congrFun (InteractingSLE.GFF.coe_testIncl hCH a') z
    rw [he]
  have hXm : Measurable[A] X := by
    rw [hXeq]
    exact ((measurable_distOn_apply a').sub_const _).comp (comap_measurable _)
  have hind : Indep B A P :=
    (indep_passive_scalar hCH D.isOpen hDH hdis M h measurable_id hb).symm
  obtain ⟨hX2,_,_⟩ := centered_moments M hOldO hOldH h a
  obtain ⟨hY2,hY0,_⟩ := centered_moments M hOldO hOldH h b
  have hv : greenCov (points C∪points D) b b = greenCov (points D) b b := by
    change greenCov ((C:Set ℂ)∪(D:Set ℂ)) b b = greenCov (D:Set ℂ) b b
    rw [greenCov_union C.isOpen D.isOpen hCH hDH hdis,
      greenCov_off_right b b (hdis.mono_right hb),zero_add]
  have hYlaw : @Measure.map HField ℝ (DistOn.measurableSpace hWin) _ Y P = gaussianReal 0 (greenCov (points D) b b).toNNReal := by
    change @Measure.map HField ℝ (DistOn.measurableSpace hWin) _
      ((fun x : ℝ => x-M b) ∘ fun g : HField => g b) P = _
    rw [← Measure.map_map (by fun_prop : Measurable fun x : ℝ => x-M b) (measurable_distOn_apply b),h,hv,
      gaussianReal_map_sub_const,sub_self]
  have hc : ∫ g,cis (Y g)∂P = charGaussian 0 (greenCov (points D) b b) := by
    have he := charFun_gaussianReal (μ:=0) (v:=(greenCov (points D) b b).toNNReal) 1
    rw [← hYlaw,charFun_apply_real] at he
    have hi : AEStronglyMeasurable (fun x : ℝ => Complex.exp ((1:ℂ)*(x:ℂ)*Complex.I))
        (@Measure.map HField ℝ (DistOn.measurableSpace hWin) _ Y P) := by fun_prop
    rw [integral_map hYm.aemeasurable hi] at he
    simpa only [cis,charGaussian,one_mul,one_pow,Complex.ofReal_zero,mul_zero,zero_mul,zero_sub,
      Real.coe_toNNReal _ (InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg D.isOpen hDH b)] using he
  have hpair := condExp_gaussian_add_of_indep hG hAm hYm.comap_le hind hXm (comap_measurable Y)
    (hX2.integrable one_le_two) (hY2.integrable one_le_two) hY0 hc (hactive a ha)
  have he : (fun g : HField => X g+Y g) = fun g => g (a+b)-M (a+b) := by
    funext g
    simp only [X,Y,map_add]
    ring
  have he' : (fun g => cis (X g+Y g)) = fun g => cis (g (a+b)-M (a+b)) := by
    funext g
    exact congrArg cis (congrFun he g)
  rw [he'] at hpair
  filter_upwards [hpair,hV] with g hg hv'
  exact hg.trans (congrArg (charGaussian (P[fun g' => g' (a+b)-M (a+b)|G] g))
    (pair_covariance hv'.1 D.isOpen hv'.2 hCH hDH hdis ha hb).symm)

end IGBlueprint.Lib.N42_1ComponentPair

#print axioms IGBlueprint.Lib.N42_1ComponentPair.pair_covariance
#print axioms IGBlueprint.Lib.N42_1ComponentPair.all_ambient_after_active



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
    simp_rw [hfac]
    rw [integral_const_mul,← he]
    change P[fun x => cis (x (c • φ)-M (c • φ))|observed Z] g = _ at hc
    rw [hscale,hm,Pi.smul_apply,smul_eq_mul,hcov] at hc
    change cis (c*M φ)*P[fun x => cis (x (c • φ)-M (c • φ))|observed Z] g=_
    rw [hc]
    unfold cis charGaussian
    rw [← Complex.exp_add]
    congr 1
    push_cast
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



/-! The conditional mean is harmonic on a disjoint union of the new
active component and the old passive components. Harmonicity on the
complement of an observed compact curve is a measurable event. -/

set_option autoImplicit false
noncomputable section

open Set Topology Filter MeasureTheory LQGMetric
open scoped Classical

namespace IGBlueprint.Lib.N42_1HarmonicUnion

open InteractingSLE N42_1HarmonicLimit N4_1

/-- A compactly supported ambient test in a disjoint union of two open
sets is exactly a sum of tests supported in the respective open sets. -/
theorem exists_split_tests {C D : Window} (hdis : Disjoint (points C) (points D))
    {φ : HTest} (hφ : tsupport (φ:ℂ→ℝ) ⊆ points C∪points D) :
    ∃ a b : HTest, a+b=φ ∧ tsupport (a:ℂ→ℝ) ⊆ points C ∧ tsupport (b:ℂ→ℝ) ⊆ points D := by
  let K := tsupport (φ:ℂ→ℝ)
  have he : K∩points C=K\points D := by
    ext z
    constructor
    · exact fun h => ⟨h.1,fun hd => Set.disjoint_left.1 hdis h.2 hd⟩
    · exact fun h => ⟨h.1,(hφ h.1).resolve_right h.2⟩
  have hKC : IsCompact (K∩points C) := by rw [he]; exact φ.hasCompactSupport.isCompact.diff D.isOpen
  obtain ⟨W,hWo,hKW,hWC,hWc⟩ := exists_open_between_and_isCompact_closure hKC C.isOpen inter_subset_right
  obtain ⟨χ,hχ,hχrange,hχsupp,hχone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) hWo hKC.isClosed hKW
  have hts : tsupport χ=closure W := by rw [tsupport,hχsupp]
  let u : Test C := ⟨χ,hχ,by rwa [HasCompactSupport,hts],by rwa [hts]⟩
  let a : HTest := activeCut u φ
  let b : HTest := φ-a
  have ha : tsupport (a:ℂ→ℝ) ⊆ points C := activeCut_support u φ
  have hbK : tsupport (b:ℂ→ℝ) ⊆ K := (tsupport_sub _ _).trans
    (union_subset subset_rfl tsupport_mul_subset_right)
  have hbC : tsupport (b:ℂ→ℝ) ⊆ (points C)ᶜ := by
    apply C.isOpen.isClosed_compl.closure_subset_iff.2
    intro z hz
    by_contra hnot
    have hzC : z∈points C := not_not.1 hnot
    have hzero : b z=0 := by
      by_cases hzK : z∈K
      · have hχz := (hχone z).1 ⟨hzK,hzC⟩
        change φ z-χ z*φ z=0
        rw [hχz,one_mul,sub_self]
      · have hφz := image_eq_zero_of_notMem_tsupport hzK
        change φ z-χ z*φ z=0
        simp [hφz]
    exact hz hzero
  refine ⟨a,b,by dsimp [b]; abel,ha,?_⟩
  exact fun z hz => (hφ (hbK hz)).resolve_left (hbC hz)

/-- A distribution harmonic on each of two disjoint open components
is harmonic on their union. -/
theorem harmonic_union {C D : Window} (hdis : Disjoint (points C) (points D)) {T : HField}
    (hC : IsHarmonicDistOn T (points C)) (hD : IsHarmonicDistOn T (points D)) :
    IsHarmonicDistOn T (points C∪points D) := by
  obtain ⟨u,hu,huT⟩ := hC
  obtain ⟨v,hv,hvT⟩ := hD
  let f (z : ℂ) := if z∈points C then u z else v z
  refine ⟨f,?_,?_⟩
  · intro z hz
    rcases hz with hz | hz
    · have he : f=ᶠ[𝓝 z] u := Filter.Eventually.mono (C.isOpen.mem_nhds hz) fun w hw => if_pos hw
      exact (InnerProductSpace.harmonicAt_congr_nhds he).2 (hu z hz)
    · have he : f=ᶠ[𝓝 z] v := Filter.Eventually.mono (D.isOpen.mem_nhds hz) fun w hw => if_neg fun h => Set.disjoint_left.1 hdis h hw
      exact (InnerProductSpace.harmonicAt_congr_nhds he).2 (hv z hz)
  · intro φ hφ
    obtain ⟨a,b,rfl,ha,hb⟩ := exists_split_tests hdis hφ
    have hfa : (fun z=>f z*a z) = fun z=>u z*a z := by
      funext z
      by_cases hz : z∈points C
      · simp [f,hz]
      · have he := image_eq_zero_of_notMem_tsupport (f := (a:ℂ→ℝ)) (fun hs=>hz (ha hs))
        simp [he]
    have hfb : (fun z=>f z*b z) = fun z=>v z*b z := by
      funext z
      by_cases hz : z∈points D
      · simp [f,show z∉points C from fun h => Set.disjoint_left.1 hdis h hz]
      · have he := image_eq_zero_of_notMem_tsupport (f := (b:ℂ→ℝ)) (fun hs=>hz (hb hs))
        simp [he]
    let a' : Test C := ⟨a,a.contDiff,a.hasCompactSupport,ha⟩
    let b' : Test D := ⟨b,b.contDiff,b.hasCompactSupport,hb⟩
    have hi : Integrable fun z=>u z*a z := N25_2.integrable_mul_test hu.continuousOn a'
    have hj : Integrable fun z=>v z*b z := N25_2.integrable_mul_test hv.continuousOn b'
    have he : (fun z=>f z*(a+b) z) = fun z=>f z*a z+f z*b z := by funext z; simp [mul_add]
    rw [map_add,huT a ha,hvT b hb,he,integral_add (hfa.symm ▸ hi) (hfb.symm ▸ hj),hfa,hfb]

/-- The harmonicity event over an observed curve's complement is Borel.
Only a countable family of fixed open windows is tested. -/
theorem measurable_harmonic_complement {Ω : Type} [MeasurableSpace Ω] {T : Ω → HField}
    {q : Ω → Curve} (hT : Measurable T) (hq : Measurable q) :
    MeasurableSet {ω | IsHarmonicDistOn (T ω) (H \ (q ω).finiteTrace)} := by
  have hsub (i : BasisIndex) : MeasurableSet {ω | (localWindow i:Set ℂ) ⊆ H \ (q ω).finiteTrace} := by
    have he : {ω | (localWindow i:Set ℂ) ⊆ H \ (q ω).finiteTrace} =
        ⋂ n : ℕ, {ω | Disjoint (exhaustK (localWindow i) n : Set ℂ) (q ω).finiteTrace} := by
      ext ω
      simp only [mem_setOf_eq,mem_iInter]
      constructor
      · intro h n
        exact Set.disjoint_left.2 fun z hz htrace => (h (exhaustK_subset _ _ hz)).2 htrace
      · intro h z hz
        obtain ⟨n,hn⟩ := exists_exhaustK_superset (localWindow i) isCompact_singleton (singleton_subset_iff.2 hz)
        exact ⟨localWindow_le i hz,fun htrace => Set.disjoint_left.1 (h n) (hn (mem_singleton z)) htrace⟩
    rw [he]
    apply MeasurableSet.iInter
    intro n
    have he : {ω | Disjoint (↑(exhaustK (localWindow i) n) : Set ℂ) (q ω).finiteTrace} =
        q ⁻¹' {c | Disjoint c.finiteTrace ↑(exhaustK (localWindow i) n)} := by
      ext ω
      exact disjoint_comm
    rw [he]
    exact hq (measurableSet_disjoint_finiteTrace (exhaustK (localWindow i) n).isCompact.isClosed)
  have he : {ω | IsHarmonicDistOn (T ω) (H \ (q ω).finiteTrace)} =
      ⋂ i : BasisIndex, {ω | (localWindow i:Set ℂ) ⊆ H \ (q ω).finiteTrace →
        IsHarmonicDistOn (T ω) (localWindow i)} := by
    ext ω
    simp only [mem_setOf_eq,mem_iInter]
    constructor
    · intro h i hi
      exact LocalSets.IsHarmonicDistOn.mono h hi
    · exact harmonic_of_localWindows (N4_5K.offTr (q ω)).isOpen sdiff_subset
  rw [he]
  apply MeasurableSet.iInter
  intro i
  have hs : MeasurableSet {ω | IsHarmonicDistOn (T ω) (localWindow i)} :=
    hT (InteractingSLE.Sec5.Aux61GHist.measurableSet_isHarmonicDistOn (localWindow_le i))
  exact (hsub i).imp hs

end IGBlueprint.Lib.N42_1HarmonicUnion

#print axioms IGBlueprint.Lib.N42_1HarmonicUnion.harmonic_union
#print axioms IGBlueprint.Lib.N42_1HarmonicUnion.measurable_harmonic_complement



/-! The old passive component keeps its conditional mean under any
active-only observation. This applies simultaneously to its harmonic
Laplacian tests and gives harmonicity on the new full complement. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1PassiveMean

open InteractingSLE InteractingSLE.LocalSets LQGMetric.MarkovZB LQGMetric.MarkovAsm
open N42_1ComponentExtend N42_1GaussianProcess N42_1HarmonicUnion

variable {P : Measure HField} [IsProbabilityMeasure P] (M : HField)
  {C D : Window} (hCH : C ≤ hWin) (hDH : D ≤ hWin)
  (hdis : Disjoint (points C) (points D))
  (h : ∀ φ : HTest, P.map (fun g => g φ) =
    gaussianReal (M φ) (greenCov (points C∪points D) φ φ).toNNReal)

include hCH hDH hdis h

set_option maxHeartbeats 2000000

/-- Centered passive evaluations have conditional mean zero after refining
any part of the record that depends only on the old active field. -/
theorem passive_mean_zero {G : MeasurableSpace HField}
    (hG : G ≤ observed (restrictField (U:=hWin) C))
    {φ : HTest} (hφ : tsupport (φ:ℂ→ℝ) ⊆ points D) :
    P[fun g => g φ-M φ|G] =ᵐ[P] fun _ => 0 := by
  let Y (g : HField) := g φ-M φ
  let A := observed (restrictField (U:=hWin) C)
  let B := observed Y
  have hAm : A ≤ DistOn.measurableSpace hWin := (N25_2.measurable_restrictField hCH).comap_le
  have hYm : @Measurable HField ℝ (DistOn.measurableSpace hWin) _ Y := (measurable_distOn_apply φ).sub_const _
  have hind : Indep B A P :=
    (indep_passive_scalar hCH D.isOpen hDH hdis M h measurable_id hφ).symm
  obtain ⟨_,h0,_⟩ := centered_moments M (C.isOpen.union D.isOpen) (union_subset hCH hDH) h φ
  have he := condExp_indep_eq hYm.comap_le (hG.trans hAm) (comap_measurable Y).stronglyMeasurable
    (indep_of_indep_of_le_right hind hG)
  simpa only [Y,h0] using he

/-- In the refined ambient conditional mean, every passive Laplacian
test still vanishes. The whole old passive domain is harmonic. -/
theorem harmonic_passive {G : MeasurableSpace HField}
    (hG : G ≤ observed (restrictField (U:=hWin) C))
    {M' : HField → HField} (hMD : IsHarmonicDistOn M (points D))
    (hM' : ∀ φ : HTest, (fun g => M' g φ) =ᵐ[P]
      fun g => M φ+P[fun f => f φ-M φ|G] g) :
    ∀ᵐ g ∂P, IsHarmonicDistOn (M' g) (points D) := by
  have hzero (j : ℕ × ℕ) : ∀ᵐ g ∂P, M' g (lapTest D (toZs (distGen D j))) = 0 := by
    let f := toZs (distGen D j)
    let φ := lapTest D f
    have hφ : tsupport (φ:ℂ→ℝ) ⊆ points D :=
      (tsupport_lapTest_subset hDH f).trans f.2.2.2
    have hz := IsHarmonicDistOn.apply_lapTest_eq_zero D.isOpen hMD hDH subset_rfl f
    filter_upwards [hM' φ,passive_mean_zero M hCH hDH hdis h hG hφ] with g hg hp
    rw [hg,hp,add_zero]
    exact hz
  filter_upwards [ae_all_iff.2 hzero] with g hg
  exact isHarmonicDistOn_of_lapTest hDH hg

/-- Once the active conditional mean is harmonic on its new trace
complement, the ambient conditional mean is harmonic on the whole
refined complement. -/
theorem harmonic_refined {G : MeasurableSpace HField}
    (hG : G ≤ observed (restrictField (U:=hWin) C))
    {M' : HField → HField} (hMD : IsHarmonicDistOn M (points D))
    (hM' : ∀ φ : HTest, (fun g => M' g φ) =ᵐ[P]
      fun g => M φ+P[fun f => f φ-M φ|G] g)
    {V : HField → Set ℂ}
    (hV : ∀ᵐ g ∂P, IsOpen (V g) ∧ V g ⊆ points C ∧ IsHarmonicDistOn (M' g) (V g)) :
    ∀ᵐ g ∂P, IsHarmonicDistOn (M' g) (V g∪points D) := by
  filter_upwards [hV,harmonic_passive M hCH hDH hdis h hG hMD hM'] with g hg hd
  exact harmonic_union (C := ⟨V g,hg.1⟩) (D := D) (hdis.mono_left hg.2.1) hg.2.2 hd

end IGBlueprint.Lib.N42_1PassiveMean

#print axioms IGBlueprint.Lib.N42_1PassiveMean.passive_mean_zero
#print axioms IGBlueprint.Lib.N42_1PassiveMean.harmonic_passive
#print axioms IGBlueprint.Lib.N42_1PassiveMean.harmonic_refined
