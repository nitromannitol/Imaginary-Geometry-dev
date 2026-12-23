import IGBlueprint.Lib.N78_MsfTst
import IGBlueprint.Lib.N78_McoLoc
import IGBlueprint.Lib.N27_3K1Fib
import InteractingSLE.Spec.Sec7.LocalExtDCov

/-!
# Node 78.1, the Markov step: covariances in a fibre of the record

`sq_fib`, `mul_fib`: under a law with the characters of a Gaussian field, the second moments are the Green covariances.
`joint_law`: the joint law of the record, the independent variable and the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Msf

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N43_5Fin (Kern)
open InteractingSLE.LocalExt

section Fibre

variable {κ : Measure HField} [IsProbabilityMeasure κ] {T : HField} {U : Set ℂ}

theorem cov_nonneg (hU : IsOpen U) (hH : U ⊆ H) (φ : HTest) : 0 ≤ greenCov U φ φ :=
  (sq_nonneg _).trans_eq (zeroGFFTestCov_self_eq_norm_sq hU hH φ).symm

theorem law_fib (hU : IsOpen U) (hH : U ⊆ H) (hc : ∀ φ : HTest, ∫ g : HField, cis (g φ) ∂κ = charGaussian (T φ) (greenCov U φ φ)) (φ : HTest) :
    κ.map (fun g : HField => g φ) = gaussianReal (T φ) (greenCov U φ φ).toNNReal := by
  refine N21_2.gaussian_of_rational_chars (measurable_distOn_apply φ) _ _ (cov_nonneg hU hH φ) fun q => ?_
  have h := hc ((q : ℝ) • φ)
  have e : greenCov U ((q : ℝ) • φ : HTest) ((q : ℝ) • φ : HTest) = (q : ℝ) ^ 2 * greenCov U φ φ := by
    show QuantumZipper.zeroGFFTestCov U _ _ = _ * QuantumZipper.zeroGFFTestCov U φ φ
    rw [zeroGFFTestCov_smul_left hU hH, zeroGFFTestCov_smul_right hU hH, sq, mul_assoc]
  rw [e, map_smul, smul_eq_mul] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun g => ?_)
  show cis ((q : ℝ) * g φ) = cis (g ((q : ℝ) • φ))
  rw [map_smul, smul_eq_mul]

theorem mem_fib (hU : IsOpen U) (hH : U ⊆ H) (hc : ∀ φ : HTest, ∫ g : HField, cis (g φ) ∂κ = charGaussian (T φ) (greenCov U φ φ)) (φ : HTest) :
    MemLp (fun g : HField => (g - T) φ) 2 κ := by
  have h1 : MemLp id 2 (κ.map fun g : HField => g φ) := by
    rw [law_fib hU hH hc φ]
    exact memLp_id_gaussianReal 2
  exact (h1.comp_of_map (measurable_distOn_apply φ).aemeasurable).sub (memLp_const (T φ))

theorem sq_fib (hU : IsOpen U) (hH : U ⊆ H) (hc : ∀ φ : HTest, ∫ g : HField, cis (g φ) ∂κ = charGaussian (T φ) (greenCov U φ φ)) (φ : HTest) :
    ∫ g : HField, (g - T) φ ^ 2 ∂κ = greenCov U φ φ := by
  have hm := (measurable_distOn_apply (U := hWin) φ).aemeasurable (μ := κ)
  have h1 : ∫ g : HField, (g - T) φ ^ 2 ∂κ = ∫ x, (x - T φ) ^ 2 ∂κ.map fun g : HField => g φ :=
    (integral_map (f := fun x : ℝ => (x - T φ) ^ 2) hm (by fun_prop)).symm
  have h2 : Var[id; gaussianReal (T φ) (greenCov U φ φ).toNNReal] = ∫ x, (x - T φ) ^ 2 ∂gaussianReal (T φ) (greenCov U φ φ).toNNReal := by
    rw [variance_eq_integral measurable_id.aemeasurable]
    simp
  rw [h1, law_fib hU hH hc φ, ← h2, variance_id_gaussianReal, Real.coe_toNNReal _ (cov_nonneg hU hH φ)]

theorem mul_fib (hU : IsOpen U) (hH : U ⊆ H) (hc : ∀ φ : HTest, ∫ g : HField, cis (g φ) ∂κ = charGaussian (T φ) (greenCov U φ φ)) (φ ψ : HTest) :
    ∫ g : HField, (g - T) φ * (g - T) ψ ∂κ = greenCov U φ ψ := by
  have h1 := sq_fib hU hH hc (φ + ψ)
  have h2 := sq_fib hU hH hc φ
  have h3 := sq_fib hU hH hc ψ
  have m1 := mem_fib hU hH hc φ
  have m2 := mem_fib hU hH hc ψ
  have e : greenCov U (φ + ψ : HTest) (φ + ψ : HTest) = greenCov U φ φ + 2 * greenCov U φ ψ + greenCov U ψ ψ := by
    show QuantumZipper.zeroGFFTestCov U _ _ =
      QuantumZipper.zeroGFFTestCov U φ φ + 2 * QuantumZipper.zeroGFFTestCov U φ ψ + QuantumZipper.zeroGFFTestCov U ψ ψ
    rw [zeroGFFTestCov_add_left hU hH, zeroGFFTestCov_add_right hU hH, zeroGFFTestCov_add_right hU hH, zeroGFFTestCov_comm hU hH ψ φ]
    ring
  have i12 : Integrable (fun g : HField => (g - T) φ * (g - T) ψ) κ := m1.integrable_mul m2
  have h4 : ∫ g : HField, (g - T) (φ + ψ) ^ 2 ∂κ =
      ∫ g : HField, (g - T) φ ^ 2 ∂κ + 2 * ∫ g : HField, (g - T) φ * (g - T) ψ ∂κ + ∫ g : HField, (g - T) ψ ^ 2 ∂κ := by
    rw [← integral_const_mul, ← integral_add m1.integrable_sq (i12.const_mul 2)]
    refine Eq.trans ?_ (integral_add (m1.integrable_sq.add (i12.const_mul 2)) m2.integrable_sq)
    refine integral_congr_ae (.of_forall fun g => ?_)
    show (g - T) (φ + ψ) ^ 2 = (g - T) φ ^ 2 + 2 * ((g - T) φ * (g - T) ψ) + (g - T) ψ ^ 2
    rw [map_add]
    ring
  rw [h1, h2, h3, e] at h4
  linarith

end Fibre

section Joint

variable {Y : Type} [MeasurableSpace Y] {F : HField → Y} {P : Measure HField} [IsProbabilityMeasure P] {Ω Ξ : Type} [MeasurableSpace Ω]
  [MeasurableSpace Ξ] {W : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure W] [IsProbabilityMeasure Q] {η : Ξ → HField} {ξ : Ξ → Ω}

/-- **The joint law** of record, independent variable and field. -/
theorem joint_law (hF : Measurable F) (hη : Measurable η) (hξ : Measurable ξ) (hmap : Q.map (fun x => (η x, ξ x)) = P.prod W)
    (K : Kernel Y HField) [IsMarkovKernel K] (hK : (P.map F) ⊗ₘ K = P.map fun h => (F h, h)) :
    Q.map (fun x => ((F (η x), ξ x), η x)) = (Q.map fun x => (F (η x), ξ x)) ⊗ₘ (K.comap Prod.fst measurable_fst) := by
  have hR : Measurable fun x => (F (η x), ξ x) := (hF.comp hη).prodMk hξ
  have hpF : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have hpQ : IsProbabilityMeasure (Q.map fun x => (F (η x), ξ x)) := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
  have h0 : Q.map (fun x => (F (η x), ξ x)) = (P.map F).prod W := by
    have h1 : Q.map (fun x => (F (η x), ξ x)) = (Q.map fun x => (η x, ξ x)).map (Prod.map F id) :=
      (Measure.map_map (hF.prodMap measurable_id) (hη.prodMk hξ)).symm
    rw [h1, hmap, ← Measure.map_prod_map P W hF measurable_id, Measure.map_id]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Measure.lintegral_compProd hf, h0, lintegral_map hf (hR.prodMk hη)]
  have m1 : Measurable fun z : HField × Ω => f ((F z.1, z.2), z.1) :=
    hf.comp (((hF.comp measurable_fst).prodMk measurable_snd).prodMk measurable_fst)
  have e1 : ∫⁻ x, f ((F (η x), ξ x), η x) ∂Q = ∫⁻ z, f ((F z.1, z.2), z.1) ∂P.prod W := by
    rw [← hmap, lintegral_map m1 (hη.prodMk hξ)]
  rw [e1, lintegral_prod_symm' _ m1, lintegral_prod_symm' _ (hf.lintegral_kernel_prod_right' (κ := K.comap Prod.fst measurable_fst))]
  refine lintegral_congr fun ω => ?_
  have m2 : Measurable fun p : Y × HField => f ((p.1, ω), p.2) :=
    hf.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have e2 : ∫⁻ h, f ((F h, ω), h) ∂P = ∫⁻ p, f ((p.1, ω), p.2) ∂P.map fun h => (F h, h) :=
    (lintegral_map m2 (hF.prodMk measurable_id)).symm
  rw [e2, ← hK, Measure.lintegral_compProd m2]
  rfl

/-- **The conditional law of the field** given the record: one kernel, and the characters for all tests at once. -/
theorem exists_kernel {S : Y → Set ℂ} {T : HField → HField} (hF : Measurable F) (k : Kern P F S T) :
    ∃ K : Kernel Y HField, IsMarkovKernel K ∧ (P.map F) ⊗ₘ K = P.map (fun h => (F h, h)) ∧
      ∀ᵐ h ∂P, ∀ φ : HTest, ∫ g : HField, cis (g φ) ∂K (F h) = charGaussian (T h φ) (greenCov (H \ S (F h)) φ φ) := by
  have : StandardBorelSpace HField := standardBorelSpace_distOn hWin
  have : Nonempty HField := ⟨0⟩
  refine ⟨condDistrib id F P, inferInstance, compProd_map_condDistrib hF.aemeasurable measurable_id.aemeasurable, ?_⟩
  exact N27_3K1.fib_char N7_1F.hWin_adm (N22_1Fin.given_condDistrib hF.aemeasurable measurable_id.aemeasurable)
    (k.isOpen.mono fun h hh => ⟨hh, sdiff_subset⟩) k.green

end Joint

end IGBlueprint.Lib.N78_Msf
