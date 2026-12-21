import IGBlueprint.Lib.N20_1T
import IGBlueprint.Fields
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import IGBlueprint.Lib.N2_2PTest
import IGBlueprint.Lib.N21_2KernelMean
import IGBlueprint.Lib.N25_2Markov
import InteractingSLE.Spec.Supplement.GW3LawJointIndep
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic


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
