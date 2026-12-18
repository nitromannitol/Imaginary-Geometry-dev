import IGBlueprint.Lib.N29_1BankEnergy
import InteractingSLE.Spec.Sobolev.CondMean
import LQGMetric.Dimension.GMCCircle

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint
open QuantumZipper (zeroSpace dirichletEnergyOn dualNormSq dualCov zeroGFFTestCov testMeasPos testMeasNeg)

/-- A separated, unit-mass nonnegative test supported within height ε of the real
bank has variance at most `2π ε M`, with M a uniform bound on its horizontal bump. -/
theorem separated_bank_cov_le {ψ η : ℝ → ℝ} (hψc : Continuous ψ) (hηc : Continuous η)
    (hψ : ∀ x, 0 ≤ ψ x) (hη : ∀ y, 0 ≤ η y)
    (hψmass : ∫ x, ψ x = 1) (hηmass : ∫ y, η y = 1)
    {M ε : ℝ} (hM : ∀ x, ψ x ≤ M) (hε : 0 < ε)
    (hηsupp : ∀ y, η y ≠ 0 → 0 < y ∧ y ≤ ε) :
    0 ≤ zeroGFFTestCov QuantumZipper.H (fun z => ψ z.re*η z.im) (fun z => ψ z.re*η z.im) ∧
      zeroGFFTestCov QuantumZipper.H (fun z => ψ z.re*η z.im) (fun z => ψ z.re*η z.im) ≤ 2*π*ε*M := by
  let φ := fun z : ℂ => ψ z.re*η z.im
  have hM0 : 0 ≤ M := (hψ 0).trans (hM 0)
  have hφ0 (z : ℂ) : 0 ≤ φ z := mul_nonneg (hψ _) (hη _)
  have hφc : Continuous φ := (hψc.comp Complex.continuous_re).mul (hηc.comp Complex.continuous_im)
  have hmass : ∫ z, φ z = 1 := by
    have he : (∫ z, φ z) = ∫ p : ℝ × ℝ, ψ p.1*η p.2 := by
      rw [← Complex.volume_preserving_equiv_real_prod.integral_comp Complex.measurableEquivRealProd.measurableEmbedding]
      rfl
    rw [he,show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,integral_prod_mul,hψmass,hηmass,one_mul]
  have hφi : Integrable φ := by
    by_contra hn
    rw [integral_undef hn] at hmass
    norm_num at hmass
  let ν := testMeasPos φ
  have hν : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    change (volume.withDensity fun z => ENNReal.ofReal (φ z)) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,← ofReal_integral_eq_lintegral_ofReal hφi
      (Eventually.of_forall hφ0),hmass,ENNReal.ofReal_one]
  haveI := hν
  have hηi : Integrable η := by
    by_contra hn; rw [integral_undef hn] at hηmass; norm_num at hηmass
  have hηlin : ∫⁻ y, ENNReal.ofReal (η y) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hηi (Eventually.of_forall hη),hηmass,ENNReal.ofReal_one]
  have hdim (f : ℂ → ℝ) (hf : f ∈ zeroSpace QuantumZipper.H) :
      ENNReal.ofReal ((∫ z, f z ∂ν)^2) ≤ ENNReal.ofReal (2*π*ε*M*dirichletEnergyOn QuantumZipper.H f) := by
    have hJ := InteractingSLE.Sobolev.ofReal_sq_integral_le_prob ν hf.1.continuous.measurable
    let Q := fun x : ℝ => ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖fderiv ℝ f ⟨x,t⟩‖^2)
    have hQc : Measurable Q := by
      have hc := (hf.1.continuous_fderiv (by simp)).norm.pow 2
      have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (‖fderiv ℝ f ⟨p.1,p.2⟩‖^2)) :=
        ENNReal.measurable_ofReal.comp (hc.measurable.comp Complex.measurableEquivRealProd.symm.measurable)
      exact hm.lintegral_prod_right'
    have hpoint (z : ℂ) : ENNReal.ofReal (φ z)*ENNReal.ofReal (f z^2) ≤
        (ENNReal.ofReal (ε*M)*Q z.re)*ENNReal.ofReal (η z.im) := by
      by_cases he : η z.im = 0
      · simp [φ,he]
      obtain ⟨hz0,hzε⟩ := hηsupp _ he
      have hzH : z ∈ QuantumZipper.H := hz0
      have hE := vertical_energy_bound hf hzH
      calc
        ENNReal.ofReal (φ z)*ENNReal.ofReal (f z^2) =
            ENNReal.ofReal (ψ z.re)*ENNReal.ofReal (η z.im)*ENNReal.ofReal (f z^2) := by dsimp [φ]; rw [ENNReal.ofReal_mul (hψ _)]
        _ ≤ ENNReal.ofReal M*ENNReal.ofReal (η z.im)*(ENNReal.ofReal ε*Q z.re) := by
          gcongr
          · exact hM _
          · refine hE.trans ?_
            gcongr
        _ = _ := by rw [ENNReal.ofReal_mul hε.le]; ac_rfl
    have hI : (∫⁻ z, ENNReal.ofReal (f z^2) ∂ν) ≤
        ENNReal.ofReal (ε*M)*(∫⁻ x, Q x) := by
      change (∫⁻ z, ENNReal.ofReal (f z^2) ∂(volume.withDensity fun z => ENNReal.ofReal (φ z))) ≤ _
      rw [lintegral_withDensity_eq_lintegral_mul _
        (f := fun z => ENNReal.ofReal (φ z))
        (ENNReal.measurable_ofReal.comp hφc.measurable)
        (g := fun z => ENNReal.ofReal (f z^2))
        (ENNReal.measurable_ofReal.comp (hf.1.continuous.pow 2).measurable)]
      refine (lintegral_mono hpoint).trans_eq ?_
      have hp := Complex.volume_preserving_equiv_real_prod
      rw [← hp.symm.lintegral_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding]
      change (∫⁻ p : ℝ × ℝ, (ENNReal.ofReal (ε*M)*Q p.1)*ENNReal.ofReal (η p.2)) = _
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
        lintegral_prod_mul (f := fun x => ENNReal.ofReal (ε*M)*Q x) (g := fun y => ENNReal.ofReal (η y)) ((hQc.const_mul _).aemeasurable) (ENNReal.measurable_ofReal.comp hηc.measurable).aemeasurable,
        hηlin,mul_one,lintegral_const_mul _ hQc]
    have hQint := vertical_energy_integral hf
    change (∫⁻ x, Q x) = _ at hQint
    refine hJ.trans (hI.trans_eq ?_)
    rw [hQint,← ENNReal.ofReal_mul (mul_nonneg hε.le hM0)]
    congr 1
    unfold dirichletEnergyOn
    field_simp
  have hdual : dualNormSq QuantumZipper.H (zeroSpace QuantumZipper.H) ν ≤ ENNReal.ofReal (2*π*ε*M) := by
    unfold dualNormSq
    refine iSup₂_le fun f hf => ?_
    have he := hdim f hf.1
    have hE := hf.2
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2*π*ε*M*dirichletEnergyOn QuantumZipper.H f)).1 he
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hE).2 hreal)
  have hneg : testMeasNeg φ = 0 := by
    unfold testMeasNeg
    have he : (fun z => ENNReal.ofReal (-φ z)) = 0 := by funext z; exact ENNReal.ofReal_eq_zero.2 (neg_nonpos.2 (hφ0 z))
    rw [he,withDensity_zero]
  have hzero : dualNormSq QuantumZipper.H (zeroSpace QuantumZipper.H) (0 : Measure ℂ) = 0 := by simp [dualNormSq]
  have hcov : zeroGFFTestCov QuantumZipper.H φ φ = (dualNormSq QuantumZipper.H (zeroSpace QuantumZipper.H) ν).toReal := by
    unfold zeroGFFTestCov
    rw [hneg]
    change dualCov _ _ ν ν - dualCov _ _ ν 0 - dualCov _ _ 0 ν + dualCov _ _ 0 0 = _
    rw [LQGMetric.dualCov_self_eq]
    simp [dualCov,hzero]
  change 0 ≤ zeroGFFTestCov _ φ φ ∧ zeroGFFTestCov _ φ φ ≤ _
  rw [hcov]
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  exact (ENNReal.toReal_mono (by simp) hdual).trans_eq (ENNReal.toReal_ofReal (by positivity))

end IGBlueprint.Lib.N29_1
