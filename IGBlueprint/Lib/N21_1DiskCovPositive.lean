import IGBlueprint.Lib.N21_1DiskCutCov

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal RealInnerProductSpace Classical

namespace IGBlueprint.Lib.N21_1Pair

open QuantumZipper QuantumZipper.K3

/-- Nonnegativity of the full Dirichlet covariance for an arbitrary
ambient signed disk test and any open subdomain of the disk. -/
theorem disk_greenCov_self_nonneg {O : Set ℂ} (hO : IsOpen O) (hOD : O⊆D) (φ : DiskTest) :
    0≤greenCov O φ φ := by
  have hAdm {f : ℂ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
      IsAdmissibleDual O (zeroSpace O) ((testMeasPos f).restrict O) := by
    obtain ⟨M,hM⟩ := hfc.exists_bound_of_continuous hf
    let g := O.indicator (fun z => ENNReal.ofReal (f z))
    have hgm : Measurable g := (ENNReal.measurable_ofReal.comp hf.measurable).indicator hO.measurableSet
    have hgb (z : ℂ) : g z≤ENNReal.ofReal M := (indicator_le_self _ _ _).trans
      (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hM z)))
    have ha := disk_density_admissible hO hOD hgm ENNReal.ofReal_lt_top hgb (fun z hz => indicator_of_notMem hz _)
    unfold testMeasPos
    rw [restrict_withDensity hO.measurableSet,← withDensity_indicator hO.measurableSet]
    exact ha
  have hP := hAdm φ.continuous φ.hasCompactSupport
  have hN : IsAdmissibleDual O (zeroSpace O) ((testMeasNeg φ).restrict O) := hAdm φ.continuous.neg φ.hasCompactSupport.neg
  have : IsFiniteMeasure (testMeasPos φ) := (isGoodMeas_withDensity φ.continuous φ.hasCompactSupport).1
  have : IsFiniteMeasure (testMeasNeg φ) := (isGoodMeas_withDensity φ.continuous.neg φ.hasCompactSupport.neg).1
  unfold greenCov zeroGFFTestCov
  rw [dualCov_zeroSpace_restrict hO (μ := testMeasPos φ) (ν := testMeasPos φ),
    dualCov_zeroSpace_restrict hO (μ := testMeasPos φ) (ν := testMeasNeg φ),
    dualCov_zeroSpace_restrict hO (μ := testMeasNeg φ) (ν := testMeasPos φ),
    dualCov_zeroSpace_restrict hO (μ := testMeasNeg φ) (ν := testMeasNeg φ)]
  rw [dualCov_eq_inner_rieszVec (isDNSpace_zeroSpace O) hP hP,
    dualCov_eq_inner_rieszVec (isDNSpace_zeroSpace O) hP hN,
    dualCov_eq_inner_rieszVec (isDNSpace_zeroSpace O) hN hP,
    dualCov_eq_inner_rieszVec (isDNSpace_zeroSpace O) hN hN]
  set p := rieszVec O (zeroSpace O) ((testMeasPos φ).restrict O)
  set n := rieszVec O (zeroSpace O) ((testMeasNeg φ).restrict O)
  have h := real_inner_self_nonneg (x := p-n)
  simp only [inner_sub_left,inner_sub_right] at h
  linarith

end IGBlueprint.Lib.N21_1Pair
