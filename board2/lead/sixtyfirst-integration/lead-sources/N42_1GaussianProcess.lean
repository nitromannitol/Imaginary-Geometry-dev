import IGBlueprint.Lib.N2_2PTest
import IGBlueprint.Lib.N21_2KernelMean
import IGBlueprint.Lib.N25_2Markov
import InteractingSLE.Spec.Supplement.GW3LawJointIndep
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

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
