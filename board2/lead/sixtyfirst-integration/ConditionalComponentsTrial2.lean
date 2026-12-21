import IGBlueprint.Lib.N4_1NoiseCutoff
import InteractingSLE.Spec.Supplement.GW3LawJointIndep
import IGBlueprint.Lib.N20_1T
import IGBlueprint.Fields
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import IGBlueprint.Lib.N21_2ConditionalGaussianAll
import IGBlueprint.Lib.N2_2Ref4
import IGBlueprint.Lib.N2_2PTest
import InteractingSLE.GFF.LocalSets.MarkovNesting
import IGBlueprint.Lib.N21_2KernelMean
import IGBlueprint.Lib.N25_2Markov
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic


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

/-! Conditional Gaussian characters extend from compactly supported
component cutoffs by L¹ approximation of the actual field pairing. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1CharLimit

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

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
    P[fun ω => cis (X ω)|G] =ᵐ[P] fun ω => charGaussian (P[X|G] ω) (V ω) := by
  have hm := condExp_tendstoInMeasure (P := P) (G := G) (X := X) (Xn := Xn) hX hXn hlim
  have hcont : Continuous cis := by unfold cis; fun_prop
  have hci (Y : Ω → ℝ) (hY : Integrable Y P) : Integrable (fun ω => cis (Y ω)) P :=
    (integrable_const (1:ℝ)).mono' (hcont.comp_aestronglyMeasurable hY.1)
      (Eventually.of_forall fun ω => (norm_cis (Y ω)).le)
  have hlimC : Tendsto (fun n => ∫ ω, ‖cis (Xn n ω)-cis (X ω)‖ ∂P) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) hlim
    apply integral_mono ((hci _ (hXn n)).sub (hci _ hX)).norm ((hXn n).sub hX).norm
    intro ω
    exact N20_1T.norm_cis_sub_le _ _
  have hc := condExp_tendstoInMeasure (P := P) (G := G) (X := fun ω => cis (X ω))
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
    rw [← integral_map (hm φ).aemeasurable stronglyMeasurable_id.aestronglyMeasurable,he,integral_id_gaussianReal]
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
