import IGBlueprint.Fields
import IGBlueprint.Lib.N20_1T
import IGBlueprint.Lib.N21_2ConditionalGaussianAll
import IGBlueprint.Lib.N21_2GivenChar
import IGBlueprint.Lib.N21_2KernelMean
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N25_2Markov
import IGBlueprint.Lib.N25_2TestIntegrable
import IGBlueprint.Lib.N2_2Act
import IGBlueprint.Lib.N2_2PTest
import IGBlueprint.Lib.N2_2Ref4
import IGBlueprint.Lib.N4_1NoiseCutoff
import IGBlueprint.Lib.N4_1NoiseHalfL2
import IGBlueprint.Lib.N4_1PairFieldCutLinear
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N4_5K
import InteractingSLE.GFF.LocalSets.GermVersion
import InteractingSLE.GFF.LocalSets.MarkovNesting
import InteractingSLE.Spec.Sec5.Aux61GHistHarmonic
import InteractingSLE.Spec.Supplement.GW3LawJointIndep
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Topology.Bases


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
  exact ⟨hcov,by simpa only [greenCov_eq_inner hV hVH] using hconv.inner hconv⟩

end IGBlueprint.Lib.N42_1ComponentCutoff

#print axioms IGBlueprint.Lib.N42_1ComponentCutoff.exists_component_tests


/-! Conditional Gaussian characters extend from compactly supported
component cutoffs by L¹ approximation of the actual field pairing. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1CharLimit

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- An L¹ approximation of an integrable random variable gives convergence
in measure of its conditional expectations. -/
theorem condExp_tendstoInMeasure {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {G : MeasurableSpace Ω} {X : Ω → E} {Xn : ℕ → Ω → E}
    (hX : Integrable X P) (hXn : ∀ n, Integrable (Xn n) P)
    (hlim : Tendsto (fun n => ∫ ω, ‖Xn n ω-X ω‖ ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n => P[Xn n|G]) atTop P[X|G] := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    (fun _ => integrable_condExp.1) integrable_condExp.1
  have hbound (n : ℕ) : eLpNorm (P[Xn n|G]-P[X|G]) 1 P ≤
      ENNReal.ofReal (∫ ω, ‖Xn n ω-X ω‖ ∂P) := by
    rw [eLpNorm_congr_ae (condExp_sub (hXn n) hX G).symm,
      eLpNorm_one_eq_lintegral_enorm,← ofReal_integral_norm_eq_lintegral_enorm integrable_condExp]
    exact ENNReal.ofReal_le_ofReal (integral_norm_condExp_le (Xn n-X))
  have hlim' := (ENNReal.continuous_ofReal.tendsto 0).comp hlim
  simp only [ENNReal.ofReal_zero] at hlim'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim'
    (fun _ => bot_le) hbound

/-- The canonical conditional mean and variance of the limiting scalar
are obtained by L¹ approximation and almost sure convergence of the
conditional variances. -/
theorem condExp_char_limit {G : MeasurableSpace Ω} {X : Ω → ℝ} {Xn : ℕ → Ω → ℝ}
    (hX : Integrable X P) (hXn : ∀ n, Integrable (Xn n) P)
    (hlim : Tendsto (fun n => ∫ ω, ‖Xn n ω-X ω‖ ∂P) atTop (𝓝 0))
    {V : Ω → ℝ} {Vn : ℕ → Ω → ℝ}
    (hV : ∀ᵐ ω ∂P, Tendsto (fun n => Vn n ω) atTop (𝓝 (V ω)))
    (hchar : ∀ n, P[fun ω => cis (Xn n ω)|G] =ᵐ[P]
      fun ω => charGaussian (P[Xn n|G] ω) (Vn n ω)) :
    letI := mΩ
    P[fun ω => cis (X ω)|G] =ᵐ[P] fun ω => charGaussian (P[X|G] ω) (V ω) := by
  letI := mΩ
  have hm := condExp_tendstoInMeasure (mΩ := mΩ) (P := P) (G := G) (X := X) (Xn := Xn) hX hXn hlim
  have hcont : Continuous cis := by unfold cis; fun_prop
  have hci (Y : Ω → ℝ) (hY : Integrable Y P) : Integrable (fun ω => cis (Y ω)) P :=
    (integrable_const (1:ℝ)).mono' (hcont.comp_aestronglyMeasurable hY.1)
      (Eventually.of_forall fun ω => (norm_cis (Y ω)).le)
  have hlimC : Tendsto (fun n => ∫ ω, ‖cis (Xn n ω)-cis (X ω)‖ ∂P) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) hlim
    apply integral_mono ((hci _ (hXn n)).sub (hci _ hX)).norm ((hXn n).sub hX).norm
    intro ω
    exact N20_1T.norm_cis_sub_le _ _
  have hc := condExp_tendstoInMeasure (mΩ := mΩ) (P := P) (G := G) (X := fun ω => cis (X ω))
    (Xn := fun n ω => cis (Xn n ω)) (hci _ hX) (fun n => hci _ (hXn n)) hlimC
  obtain ⟨r,hr,hrm⟩ := hm.exists_seq_tendsto_ae
  obtain ⟨s,hs,hsc⟩ := (hc.comp hr.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hrm,hsc,hV,ae_all_iff.2 hchar] with ω htm htc htv he
  have hmean := htm.comp hs.tendsto_atTop
  have hvar := htv.comp (hr.tendsto_atTop.comp hs.tendsto_atTop)
  have hfun : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by unfold charGaussian; fun_prop
  have hχ := (hfun.tendsto (P[X|G] ω,V ω)).comp (hmean.prodMk_nhds hvar)
  refine tendsto_nhds_unique htc ?_
  exact hχ.congr fun n => (he (r (s n))).symm

end IGBlueprint.Lib.N42_1CharLimit

#print axioms IGBlueprint.Lib.N42_1CharLimit.condExp_tendstoInMeasure
#print axioms IGBlueprint.Lib.N42_1CharLimit.condExp_char_limit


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
    rw [← integral_map hm.aemeasurable stronglyMeasurable_id.aestronglyMeasurable,he,integral_id_gaussianReal]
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
    rw [Real.le_sqrt hpos (InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg hO hOH _)]
    simpa only [Real.norm_eq_abs,f] using hcs
  exact squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) hbound (by simpa using hlim.sqrt)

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
  refine condExp_char_limit (hInt φ) (fun n => hInt (a n+b n)) ?_
    (hV.mono fun g hg => (hcut (V g) hg.1 hg.2).2) (fun n => hpair _ _ (ha n) (hb n))
  simpa only [he] using hL

end IGBlueprint.Lib.N42_1ComponentExtend

#print axioms IGBlueprint.Lib.N42_1ComponentExtend.centered_moments
#print axioms IGBlueprint.Lib.N42_1ComponentExtend.centered_L1
#print axioms IGBlueprint.Lib.N42_1ComponentExtend.all_ambient_tests


/-! The Green covariance of an open set with disjoint open components
splits for arbitrary ambient tests, including those meeting the explored
set. An active test has zero covariance with every passive residual. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1CovSplit

open QuantumZipper QuantumZipper.K3
open InteractingSLE.Theorem14.GW3Joint

/-- Polarizing the dual Dirichlet norm on disjoint open sets gives the
additive covariance, including for tests that meet their boundary. -/
theorem dualCov_union {C D : Set ℂ} (hC : IsOpen C) (hD : IsOpen D)
    (hCH : C ⊆ H) (hDH : D ⊆ H) (hdis : Disjoint C D)
    {μ ν : Measure ℂ} (hμ : IsAdmissibleH μ) (hν : IsAdmissibleH ν) :
    dualCov (C∪D) (zeroSpace (C∪D)) μ ν =
      dualCov C (zeroSpace C) μ ν + dualCov D (zeroSpace D) μ ν := by
  have hfin (U : Set ℂ) (hU : IsOpen U) (hUH : U ⊆ H) (m : Measure ℂ) (hm : IsAdmissibleH m) :
      dualNormSq U (zeroSpace U) m ≠ ⊤ :=
    ((dualNormSq_zeroSpace_mono hU hUH).trans_lt (isAdmissibleDual_H_of_isAdmissibleH hm).2.2).ne
  have hs := isAdmissibleH_add hμ hν
  unfold dualCov
  rw [dualNormSq_union_of_disjoint hC hD hdis (μ+ν),
    dualNormSq_union_of_disjoint hC hD hdis μ,dualNormSq_union_of_disjoint hC hD hdis ν,
    ENNReal.toReal_add (hfin C hC hCH _ hs) (hfin D hD hDH _ hs),
    ENNReal.toReal_add (hfin C hC hCH _ hμ) (hfin D hD hDH _ hμ),
    ENNReal.toReal_add (hfin C hC hCH _ hν) (hfin D hD hDH _ hν)]
  ring

/-- The Green covariance against arbitrary ambient tests is additive on
disjoint open sets contained in the half-plane. -/
theorem greenCov_union {C D : Set ℂ} (hC : IsOpen C) (hD : IsOpen D)
    (hCH : C ⊆ H) (hDH : D ⊆ H) (hd : Disjoint C D) (φ ψ : HTest) :
    greenCov (C∪D) φ ψ = greenCov C φ ψ + greenCov D φ ψ := by
  have hp (t : HTest) := isAdmissibleH_testMeasPos_of t.continuous t.hasCompactSupport
    (t.tsupport_subset.trans QuantumZipper.K3.H_subset_Hbar_K3)
  have hn (t : HTest) := isAdmissibleH_testMeasNeg_of t.continuous t.hasCompactSupport
    (t.tsupport_subset.trans QuantumZipper.K3.H_subset_Hbar_K3)
  unfold greenCov zeroGFFTestCov
  rw [dualCov_union hC hD hCH hDH hd (hp φ) (hp ψ),
    dualCov_union hC hD hCH hDH hd (hp φ) (hn ψ),
    dualCov_union hC hD hCH hDH hd (hn φ) (hp ψ),
    dualCov_union hC hD hCH hDH hd (hn φ) (hn ψ)]
  ring

/-- A measure with no mass in the relevant domain has zero dual
covariance with every other measure of finite mass. -/
theorem dualCov_zero_right {D : Set ℂ} {μ ν : Measure ℂ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hν : ν D=0) :
    dualCov D (zeroSpace D) μ ν=0 := by
  have h1 : dualNormSq D (zeroSpace D) (μ+ν)=dualNormSq D (zeroSpace D) μ :=
    dualNormSq_congr_integral fun f hf => integral_add_measure_of_null hf hν
  have h2 : dualNormSq D (zeroSpace D) ν=0 := by
    rw [← dualNormSq_zero_measure D]
    exact dualNormSq_congr_integral fun f hf => by
      rw [integral_eq_zero_of_mem_zeroSpace hf hν,integral_zero_measure]
  unfold dualCov
  rw [h1,h2,ENNReal.toReal_zero]
  ring

/-- A test supported outside the open domain has zero covariance in it
with every ambient test. -/
theorem greenCov_off_right {D : Set ℂ} (φ ψ : HTest)
    (hd : Disjoint D (tsupport (ψ : ℂ → ℝ))) : greenCov D φ ψ=0 := by
  have hp (t : HTest) := isAdmissibleH_testMeasPos_of t.continuous t.hasCompactSupport
    (t.tsupport_subset.trans QuantumZipper.K3.H_subset_Hbar_K3)
  have hn (t : HTest) := isAdmissibleH_testMeasNeg_of t.continuous t.hasCompactSupport
    (t.tsupport_subset.trans QuantumZipper.K3.H_subset_Hbar_K3)
  haveI : IsFiniteMeasure (testMeasPos φ) := (hp φ).1
  haveI : IsFiniteMeasure (testMeasNeg φ) := (hn φ).1
  haveI : IsFiniteMeasure (testMeasPos ψ) := (hp ψ).1
  haveI : IsFiniteMeasure (testMeasNeg ψ) := (hn ψ).1
  have hsub : D ⊆ (tsupport (ψ : ℂ → ℝ))ᶜ := fun z hz hz' => Set.disjoint_left.1 hd hz hz'
  have hP : testMeasPos ψ D=0 := measure_mono_null hsub (LQGMetric.testMeasPos_compl_tsupport ψ)
  have hN : testMeasNeg ψ D=0 := measure_mono_null hsub (LQGMetric.testMeasNeg_compl_tsupport ψ)
  unfold greenCov zeroGFFTestCov
  rw [dualCov_zero_right hP,dualCov_zero_right hN,dualCov_zero_right hP,dualCov_zero_right hN]
  ring

end IGBlueprint.Lib.N42_1CovSplit

#print axioms IGBlueprint.Lib.N42_1CovSplit.greenCov_union
#print axioms IGBlueprint.Lib.N42_1CovSplit.greenCov_off_right


/-! Conditioning on a record of the active component leaves the Gaussian
contribution from an independent passive component unchanged. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1IndependentPart

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The conditional characteristic function factors through the active
sigma algebra, with the passive factor averaged unconditionally. -/
theorem condExp_cis_add_of_indep {G A D : MeasurableSpace Ω}
    (hGA : G ≤ A) (hA : A ≤ mΩ) (hD : D ≤ mΩ) (hind : Indep D A P)
    {X Y : Ω → ℝ} (hx : Measurable[A] X) (hy : Measurable[D] Y) :
    P[fun ω => cis (X ω+Y ω)|G] =ᵐ[P] fun ω =>
      P[fun ω => cis (X ω)|G] ω * (∫ ω', cis (Y ω') ∂P) := by
  let f := fun ω => cis (X ω)
  let g := fun ω => cis (Y ω)
  have hc : Continuous cis := by unfold cis; fun_prop
  have hf : StronglyMeasurable[A] f := (hc.measurable.comp hx).stronglyMeasurable
  have hg : StronglyMeasurable[D] g := (hc.measurable.comp hy).stronglyMeasurable
  have hfi : Integrable f P := (integrable_const (1:ℝ)).mono' (hf.mono hA).aestronglyMeasurable
    (Eventually.of_forall fun ω => (norm_cis (X ω)).le)
  have hgi : Integrable g P := (integrable_const (1:ℝ)).mono' (hg.mono hD).aestronglyMeasurable
    (Eventually.of_forall fun ω => (norm_cis (Y ω)).le)
  have hfg : Integrable (fun ω => f ω*g ω) P := (integrable_const (1:ℝ)).mono'
    ((hf.mono hA).mul (hg.mono hD)).aestronglyMeasurable
    (Eventually.of_forall fun ω => by simp [f,g,norm_mul,norm_cis])
  have hprod : (fun ω => cis (X ω+Y ω)) = fun ω => f ω*g ω := by
    funext ω
    simp only [f,g,cis,← Complex.exp_add,Complex.ofReal_add,add_mul]
  have hpass := condExp_indep_eq hD hA hg hind
  have hpull := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hf hfg hgi
  have hmid : P[fun ω => f ω*g ω|A] =ᵐ[P] fun ω => (∫ ω',g ω' ∂P) • f ω := by
    filter_upwards [hpull,hpass] with ω h1 h2
    simpa [h2,smul_eq_mul,mul_comm] using h1
  rw [hprod]
  calc
    _ =ᵐ[P] P[P[fun ω => f ω*g ω|A]|G] := (condExp_condExp_of_le hGA hA).symm
    _ =ᵐ[P] P[(∫ ω',g ω' ∂P) • f|G] := condExp_congr_ae hmid
    _ =ᵐ[P] (∫ ω',g ω' ∂P) • P[f|G] := condExp_smul _ _ _
    _ =ᵐ[P] fun ω => P[fun ω => cis (X ω)|G] ω * (∫ ω',cis (Y ω') ∂P) := by
      filter_upwards with ω
      simp [f,g,smul_eq_mul,mul_comm]

/-- An independent centred passive Gaussian contributes its variance and
zero mean when the active observation is refined. -/
theorem condExp_gaussian_add_of_indep {G A D : MeasurableSpace Ω}
    (hGA : G ≤ A) (hA : A ≤ mΩ) (hD : D ≤ mΩ) (hind : Indep D A P)
    {X Y : Ω → ℝ} (hx : Measurable[A] X) (hy : Measurable[D] Y)
    (hXi : Integrable X P) (hYi : Integrable Y P) (hY0 : ∫ ω,Y ω ∂P=0)
    {v : ℝ} (hYc : ∫ ω,cis (Y ω) ∂P=charGaussian 0 v)
    {V : Ω → ℝ} (hXc : P[fun ω => cis (X ω)|G] =ᵐ[P]
      fun ω => charGaussian (P[X|G] ω) (V ω)) :
    letI := mΩ
    P[fun ω => cis (X ω+Y ω)|G] =ᵐ[P]
      fun ω => charGaussian (P[fun ω => X ω+Y ω|G] ω) (V ω+v) := by
  letI := mΩ
  have he : P[Y|G] =ᵐ[P] fun _ => 0 := by
    have := condExp_indep_eq hD (hGA.trans hA) hy.stronglyMeasurable (indep_of_indep_of_le_right hind hGA)
    simpa only [hY0] using this
  filter_upwards [condExp_cis_add_of_indep (P := P) hGA hA hD hind hx hy,hXc,
    condExp_add hXi hYi G,he] with ω h1 h2 h3 h4
  rw [h1,h2,hYc,show (fun ω => X ω+Y ω) = X+Y from rfl,h3,Pi.add_apply,h4,add_zero]
  unfold charGaussian
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end IGBlueprint.Lib.N42_1IndependentPart

#print axioms IGBlueprint.Lib.N42_1IndependentPart.condExp_cis_add_of_indep
#print axioms IGBlueprint.Lib.N42_1IndependentPart.condExp_gaussian_add_of_indep


/-! Scalar Gaussian laws of the continuous linear field pairings determine
all finite joint Gaussian laws and covariances. Consequently the old
active and passive open components are independent under a fixed record. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open scoped RealInnerProductSpace NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1GaussianProcess

open QuantumZipper InteractingSLE.LocalSets N2_2Integrand

/-- A scalar Gaussian law for each test is sufficient for a Gaussian
process, because every finite continuous linear combination is a test. -/
theorem gaussian_process {ν : Measure HField} [IsProbabilityMeasure ν]
    (M : HField) {O : Set ℂ} (hO : IsOpen O) (hOH : O ⊆ H)
    (h : ∀ φ : HTest, ν.map (fun g => g φ) = gaussianReal (M φ) (greenCov O φ φ).toNNReal) :
    let X : HTest → HField → ℝ := fun φ g => g φ-M φ
    IsGaussianProcess X ν ∧ (∀ φ, ∫ g,X φ g∂ν=0) ∧
      (∀ φ ψ, cov[X φ,X ψ;ν]=greenCov O φ ψ) := by
  intro X
  have hm (φ : HTest) : Measurable (X φ) := (measurable_distOn_apply φ).sub_const _
  have he (φ : HTest) : ν.map (X φ) = gaussianReal 0 (greenCov O φ φ).toNNReal := by
    change ν.map ((fun x : ℝ => x-M φ) ∘ fun g : HField => g φ)=_
    rw [← Measure.map_map (by fun_prop : Measurable fun x : ℝ => x-M φ) (measurable_distOn_apply φ),h,
      gaussianReal_map_sub_const,sub_self]
  have hg (φ : HTest) : HasGaussianLaw (X φ) ν := by
    refine ⟨(hm φ).aemeasurable,?_⟩
    rw [he]
    infer_instance
  have hv (φ : HTest) : Var[X φ;ν]=greenCov O φ φ := by
    rw [← variance_id_map (hm φ).aemeasurable,he,variance_id_gaussianReal,Real.coe_toNNReal _
      (zeroGFFTestCov_self_nonneg hO hOH φ)]
  have hcenter (φ : HTest) : ∫ g,X φ g∂ν=0 := by
    change ∫ g, id (X φ g) ∂ν = 0
    rw [← integral_map (hm φ).aemeasurable stronglyMeasurable_id.aestronglyMeasurable,he]
    exact integral_id_gaussianReal
  have hGaussian : IsGaussianProcess X ν := by
    constructor
    intro I
    let V (g : HField) : I → ℝ := fun i => X i.1 g
    have hVm : Measurable V := measurable_pi_iff.2 fun i => hm i.1
    refine ⟨hVm.aemeasurable,⟨fun L => ?_⟩⟩
    let φ : HTest := ∑ i : I, L (Pi.single i (1:ℝ)) • i.1
    have hL : L ∘ V = X φ := by
      funext g
      have hv' : V g = ∑ i : I, (V g i) • Pi.single i (1:ℝ) := by
        ext j
        simp [Finset.sum_apply,Pi.single_apply,Pi.smul_apply]
      change L (V g) = g φ-M φ
      rw [hv',map_sum,map_sum,map_sum,← Finset.sum_sub_distrib]
      simp only [map_smul,smul_eq_mul,φ,V,X]
      apply Finset.sum_congr rfl
      intro i _
      ring
    change (ν.map V).map L = gaussianReal (∫ y,L y ∂ν.map V) (Var[L;ν.map V]).toNNReal
    rw [Measure.map_map L.continuous.measurable hVm,integral_map hVm.aemeasurable L.continuous.aestronglyMeasurable,
      variance_map L.continuous.aemeasurable hVm.aemeasurable,hL]
    have heq : (fun g => L (V g)) = X φ := hL
    rw [heq]
    exact (hg φ).map_eq_gaussianReal
  refine ⟨hGaussian,hcenter,fun φ ψ => ?_⟩
  have hvAdd := variance_add (hg φ).memLp_two (hg ψ).memLp_two
  have hsum : X (φ+ψ)=X φ+X ψ := by
    funext g
    simp only [X,map_add,Pi.add_apply]
    ring
  rw [← hsum,hv,hv,hv] at hvAdd
  have hc (f g : HTest) : greenCov O f g=⟪covL hO hOH f,covL hO hOH g⟫ := greenCov_eq_inner hO hOH f g
  rw [hc,hc,hc,map_add,inner_add_left,inner_add_right,inner_add_right] at hvAdd
  rw [real_inner_comm (covL hO hOH φ) (covL hO hOH ψ)] at hvAdd
  rw [hc]
  linarith

/-- Two separated open pieces of the old surviving set have independent
full test-coordinate families under the conditional Gaussian field law. -/
theorem indep_component_coords {ν : Measure HField} [IsProbabilityMeasure ν]
    (M : HField) {C D : Set ℂ} (hC : IsOpen C) (hD : IsOpen D)
    (hCH : C ⊆ H) (hDH : D ⊆ H) (hdis : Disjoint C D)
    (h : ∀ φ : HTest, ν.map (fun g => g φ) =
      gaussianReal (M φ) (greenCov (C∪D) φ φ).toNNReal) :
    IndepFun (fun g (φ : {φ : HTest // tsupport (φ:ℂ→ℝ) ⊆ C}) => g φ.1-M φ.1)
      (fun g (ψ : {ψ : HTest // tsupport (ψ:ℂ→ℝ) ⊆ D}) => g ψ.1-M ψ.1) ν := by
  let O := C∪D
  have hO : IsOpen O := hC.union hD
  have hOH : O ⊆ H := union_subset hCH hDH
  obtain ⟨hG,_,hCov⟩ := gaussian_process M hO hOH h
  let E (i : Bool) := if i then D else C
  have hEo (i : Bool) : IsOpen (E i) := by cases i <;> simp [E,hC,hD]
  have hEC (i : Bool) : E i ⊆ O := by cases i <;> simp [E,O,subset_union_left,subset_union_right]
  have hOE (i : Bool) : IsOpen (O \ E i) := by
    cases i
    · have he : O \ E false = D := by
        ext z
        change ((z∈C ∨ z∈D) ∧ z∉C) ↔ z∈D
        exact ⟨fun hz => by tauto,fun hz => ⟨Or.inr hz,fun hz' => Set.disjoint_left.1 hdis hz' hz⟩⟩
      rw [he]; exact hD
    · have he : O \ E true = C := by
        ext z
        change ((z∈C ∨ z∈D) ∧ z∉D) ↔ z∈C
        exact ⟨fun hz => by tauto,fun hz => ⟨Or.inl hz,fun hz' => Set.disjoint_left.1 hdis hz hz'⟩⟩
      rw [he]; exact hC
  have hpair : Pairwise fun i j : Bool => Disjoint (E i) (E j) := by
    intro i j hij
    cases i <;> cases j <;> simp_all [E,hdis,hdis.symm]
  have hi := InteractingSLE.Theorem14.GW3Joint.iIndepFun_restrict_of_cov hO hOH
    (hG.comp_right (fun φ : {φ : HTest // tsupport (φ:ℂ→ℝ) ⊆ O} => φ.1))
    (fun φ => measurable_distOn_apply φ) (fun φ ψ _ _ => hCov φ ψ) hEo hOE hEC hpair
  simpa [E] using hi.indepFun (i := false) (j := true) (by decide)


/-- A field restricted to a fixed open window is a Borel function of the
ambient centred test coordinates supported in that window. -/
theorem restriction_reader (C : Window) (hCH : C ≤ hWin) (M : HField) :
    ∃ f : ({φ : HTest // tsupport (φ:ℂ→ℝ) ⊆ points C} → ℝ) → Fld C,
      Measurable f ∧ ∀ g : HField, f (fun φ => g φ.1-M φ.1) = restrictField C g := by
  let p (c : CoordJ) : {φ : HTest // tsupport (φ:ℂ→ℝ) ⊆ points C} :=
    ⟨InteractingSLE.GFF.testIncl C hWin (comb C c),by
      rw [InteractingSLE.GFF.coe_testIncl hCH]
      exact (comb C c).tsupport_subset⟩
  let f := pairJInv C ∘ fun y : ({φ : HTest // tsupport (φ:ℂ→ℝ) ⊆ points C} → ℝ) =>
    fun c : CoordJ => y (p c)+M (p c).1
  refine ⟨f,(measurable_pairJInv C).comp (measurable_pi_iff.2 fun c => (measurable_pi_apply (p c)).add_const _),?_⟩
  intro g
  have he : (fun c => g (p c).1-M (p c).1+M (p c).1) = pairJ C (restrictField C g) := by
    funext c
    rw [sub_add_cancel,N25_2.restrictField_eq hCH]
    rfl
  change pairJInv C (fun c => g (p c).1-M (p c).1+M (p c).1) = _
  rw [he,pairJInv_pairJ]

/-- The passive scalar test is independent of every Borel observation
of the active field. This is the exact input to the conditional split. -/
theorem indep_passive_scalar {ν : Measure HField} [IsProbabilityMeasure ν] {C : Window}
    (hCH : C ≤ hWin) {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H)
    (hdis : Disjoint (points C) D) (M : HField)
    (h : ∀ φ : HTest, ν.map (fun g => g φ) =
      gaussianReal (M φ) (greenCov (points C∪D) φ φ).toNNReal)
    {Y : Type} [MeasurableSpace Y] {T : Fld C → Y} (hT : Measurable T)
    {ψ : HTest} (hψ : tsupport (ψ:ℂ→ℝ) ⊆ D) :
    IndepFun (fun g => T (restrictField C g)) (fun g => g ψ-M ψ) ν := by
  obtain ⟨f,hf,hfe⟩ := restriction_reader C hCH M
  have hi := indep_component_coords M C.isOpen hD hCH hDH hdis h
  have hj := hi.comp (hT.comp hf) (measurable_pi_apply ⟨ψ,hψ⟩)
  refine hj.congr (ae_of_all _ fun g => ?_) (ae_of_all _ fun _ => rfl)
  exact congrArg T (hfe g)

end IGBlueprint.Lib.N42_1GaussianProcess

#print axioms IGBlueprint.Lib.N42_1GaussianProcess.gaussian_process
#print axioms IGBlueprint.Lib.N42_1GaussianProcess.indep_component_coords

#print axioms IGBlueprint.Lib.N42_1GaussianProcess.restriction_reader
#print axioms IGBlueprint.Lib.N42_1GaussianProcess.indep_passive_scalar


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
  rw [zeroGFFTestCov_comm hC' hC'H b a,zeroGFFTestCov_comm hD hDH a b,hz₁,hz₂,hz₃,hz₄]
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
    rw [N25_2.restrictField_eq hCH]
    rfl
  have hXm : Measurable[A] X := by
    rw [hXeq]
    exact ((measurable_distOn_apply a').sub_const _).comp (comap_measurable _)
  have hind : Indep B A P :=
    (indep_passive_scalar hCH D.isOpen hDH hdis M h measurable_id hb).symm
  obtain ⟨hX2,_,_⟩ := centered_moments M hOldO hOldH h a
  obtain ⟨hY2,hY0,_⟩ := centered_moments M hOldO hOldH h b
  have hv : greenCov (points C∪points D) b b = greenCov (points D) b b := by
    rw [greenCov_union C.isOpen D.isOpen hCH hDH hdis,
      greenCov_off_right b b (hdis.mono_right hb),zero_add]
  have hYlaw : P.map Y = gaussianReal 0 (greenCov (points D) b b).toNNReal := by
    change P.map ((fun x : ℝ => x-M b) ∘ fun g : HField => g b)=_
    rw [← Measure.map_map (by fun_prop : Measurable fun x : ℝ => x-M b) (measurable_distOn_apply b),h,hv,
      gaussianReal_map_sub_const,sub_self]
  have hc : ∫ g,cis (Y g)∂P = charGaussian 0 (greenCov (points D) b b) := by
    have he := charFun_gaussianReal (μ:=0) (v:=(greenCov (points D) b b).toNNReal) 1
    rw [← hYlaw,charFun_apply_real,integral_map hYm.aemeasurable (by fun_prop)] at he
    simpa only [cis,charGaussian,one_mul,one_pow,Complex.ofReal_zero,mul_zero,zero_mul,zero_sub,
      Real.coe_toNNReal _ (InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg D.isOpen hDH b)] using he
  have hpair := condExp_gaussian_add_of_indep hG hAm hYm.comap_le hind hXm (comap_measurable Y)
    (hX2.integrable one_le_two) (hY2.integrable one_le_two) hY0 hc (hactive a ha)
  have he : (fun g : HField => X g+Y g) = fun g => g (a+b)-M (a+b) := by
    funext g
    simp only [X,Y,map_add]
    ring
  rw [he] at hpair
  filter_upwards [hpair,hV] with g hg hv'
  rw [hg,pair_covariance hv'.1 D.isOpen hv'.2 hCH hDH hdis ha hb]

end IGBlueprint.Lib.N42_1ComponentPair

#print axioms IGBlueprint.Lib.N42_1ComponentPair.pair_covariance
#print axioms IGBlueprint.Lib.N42_1ComponentPair.all_ambient_after_active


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
    have hmean := condExp_smul c (fun g : HField => g φ-M φ) (observed Z)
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


/-! Harmonicity of a limiting conditional mean is local on the surviving
open domain. Countable compactly supported tests allow one common
full-measure event even when the open domain is random. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology TopologicalSpace MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N42_1HarmonicLimit

open InteractingSLE InteractingSLE.LocalSets LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovAsm

/-- The finite unions of countable basis sets inside the half plane. -/
abbrev BasisIndex := Finset {s : Set ℂ // s ∈ countableBasis ℂ}

local instance : Countable {s : Set ℂ // s ∈ countableBasis ℂ} := (countable_countableBasis ℂ).to_subtype

def localWindow (i : BasisIndex) : Window :=
  ⟨H ∩ ⋃ s ∈ i, (s.1 : Set ℂ), QuantumZipper.isOpen_H.inter
    (isOpen_biUnion fun s _ => (isBasis_countableBasis ℂ).isOpen s.2)⟩

theorem localWindow_le (i : BasisIndex) : localWindow i ≤ hWin := inter_subset_left

/-- Every compact set in an open subset of the half plane has a
neighborhood from this countable family contained in that subset. -/
theorem exists_localWindow {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) (hOH : O ⊆ H) :
    ∃ i : BasisIndex, K ⊆ (localWindow i : Set ℂ) ∧ (localWindow i : Set ℂ) ⊆ O := by
  let V := {s : {s : Set ℂ // s ∈ countableBasis ℂ} | s.1 ⊆ O}
  have hcover : K ⊆ ⋃ s : V, s.1.1 := by
    intro z hz
    obtain ⟨s,hs,hzs,hsO⟩ := (isBasis_countableBasis ℂ).exists_subset_of_mem_open (hKO hz) hO
    exact mem_iUnion.2 ⟨⟨⟨s,hs⟩,hsO⟩,hzs⟩
  obtain ⟨g,hg⟩ := hK.elim_finite_subcover (fun s : V => s.1.1)
    (fun s => (isBasis_countableBasis ℂ).isOpen s.1.2) hcover
  let i : BasisIndex := g.image Subtype.val
  refine ⟨i,?_,?_⟩
  · intro z hz
    refine ⟨hOH (hKO hz),?_⟩
    obtain ⟨s,hs,hzs⟩ := mem_iUnion₂.1 (hg hz)
    exact mem_iUnion₂.2 ⟨s.1,Finset.mem_image.2 ⟨s,hs,rfl⟩,hzs⟩
  · intro z hz
    obtain ⟨s,hs,hzs⟩ := mem_iUnion₂.1 hz.2
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.1 hs
    exact v.2 hzs

/-- Harmonicity on every contained basis window implies harmonicity on the
whole open set, by the countable Laplacian-test characterization. -/
theorem harmonic_of_localWindows {T : HField} {O : Set ℂ} (hO : IsOpen O) (hOH : O ⊆ H)
    (h : ∀ i : BasisIndex, (localWindow i : Set ℂ) ⊆ O → IsHarmonicDistOn T (localWindow i)) :
    IsHarmonicDistOn T O := by
  let U : Window := ⟨O,hO⟩
  refine isHarmonicDistOn_of_lapTest (U := U) hOH fun j => ?_
  let f := toZs (distGen U j)
  obtain ⟨i,hi,hiO⟩ := exists_localWindow f.2.2.1 hO f.2.2.2 hOH
  let g : zsSub (localWindow i : Set ℂ) := ⟨f.1,f.2.1,f.2.2.1,hi⟩
  rw [lapTest_congr hOH (localWindow_le i) f g rfl]
  exact IsHarmonicDistOn.apply_lapTest_eq_zero (localWindow i).isOpen (h i hiO)
    (localWindow_le i) subset_rfl g

/-- A tested almost-sure limit of harmonic distributions is harmonic on
any open subset common to the earlier domains. No measurability of the
random domain or its support condition is needed here. -/
theorem ae_harmonic_tested_limit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → HField} {Mn : ℕ → Ω → HField} {O : Ω → Set ℂ} {On : ℕ → Ω → Set ℂ}
    (hO : ∀ᵐ ω ∂P, IsOpen (O ω) ∧ O ω ⊆ H)
    (hOn : ∀ n, ∀ᵐ ω ∂P, IsOpen (On n ω) ∧ O ω ⊆ On n ω ∧ IsHarmonicDistOn (Mn n ω) (On n ω))
    (hlim : ∀ φ : HTest, ∀ᵐ ω ∂P, Tendsto (fun n => Mn n ω φ) atTop (𝓝 (M ω φ))) :
    ∀ᵐ ω ∂P, IsHarmonicDistOn (M ω) (O ω) := by
  have he (i : BasisIndex) (j : ℕ × ℕ) := hlim (lapTest (localWindow i) (toZs (distGen (localWindow i) j)))
  filter_upwards [hO,ae_all_iff.2 hOn,ae_all_iff.2 fun i => ae_all_iff.2 (he i)] with ω h₀ hn ht
  refine harmonic_of_localWindows h₀.1 h₀.2 fun i hi => ?_
  refine isHarmonicDistOn_of_lapTest (localWindow_le i) fun j => ?_
  have hz (n : ℕ) : Mn n ω (lapTest (localWindow i) (toZs (distGen (localWindow i) j))) = 0 :=
    IsHarmonicDistOn.apply_lapTest_eq_zero (hn n).1 (hn n).2.2 (localWindow_le i) (hi.trans (hn n).2.1) _
  exact tendsto_nhds_unique (ht i j) (tendsto_const_nhds.congr fun n => (hz n).symm)

end IGBlueprint.Lib.N42_1HarmonicLimit

#print axioms IGBlueprint.Lib.N42_1HarmonicLimit.exists_localWindow
#print axioms IGBlueprint.Lib.N42_1HarmonicLimit.harmonic_of_localWindows
#print axioms IGBlueprint.Lib.N42_1HarmonicLimit.ae_harmonic_tested_limit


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
    simpa only [Set.disjoint_comm] using hq (measurableSet_disjoint_finiteTrace (exhaustK (localWindow i) n).isCompact.isClosed)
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
