import IGBlueprint.Lib.PrintedR4AGoL2
import InteractingSLE.Spec.Coupling.ProtectedKernel

/-!
# The field of the ordinary coupling on the test function of `K`

The test function of `K` reaches the real line, so the field is read on its cut-offs; they are
Cauchy in mean square.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal ContDiff
open QuantumZipper InteractingSLE IGBlueprint.PrintedIV LQGMetric
open InteractingSLE.Ito InteractingSLE.Coupling

namespace IGBlueprint.PrintedIV.R4A

/-- The variance of a zero boundary field on the half plane is the energy at time zero. -/
theorem integral_sq_zbgff {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : TestOn upperHalfPlaneOpens → Ω → ℝ}
    (hX : IsZBGFFProcess upperHalfPlaneOpens X P) (φ : TestOn upperHalfPlaneOpens) :
    MemLp (X φ) 2 P ∧
      ∫ o, (X φ o) ^ 2 ∂P = loewnerGreenEnergy (rpath (0 : ℝ≥0 → ℝ)) (0 : ℝ≥0) φ := by
  have hm : MemLp (X φ) 2 P := (hX.gaussian.hasGaussianLaw_eval φ).memLp_two
  refine ⟨hm, ?_⟩
  have h0 : rpath (0 : ℝ≥0 → ℝ) = fun _ => (0 : ℝ) := rfl
  have hw : ContinuousOn (rpath (0 : ℝ≥0 → ℝ)) (Icc 0 ((0 : ℝ≥0) : ℝ)) := by
    rw [h0]; exact continuousOn_const
  have hdis : Disjoint (upperHalfPlaneOpens : Set ℂ)
      (fwdHull (rpath (0 : ℝ≥0 → ℝ)) (0 : ℝ≥0)) := by
    rw [NNReal.coe_zero, QuantumZipper.RS.fwdHull_zero_eq_empty (by rw [h0]; exact continuous_const)]
    exact disjoint_empty _
  have h1 := zeroGFFTestCov_hullDom (w := 0) (t := 0) (V := upperHalfPlaneOpens)
    hw rfl subset_rfl hdis φ
  have h2 : hullDom (0 : ℝ≥0 → ℝ) 0 = upperHalfPlaneOpens := by
    refine TopologicalSpace.Opens.ext ?_
    rw [coe_hullDom hw, NNReal.coe_zero,
      QuantumZipper.RS.fwdHull_zero_eq_empty (by rw [h0]; exact continuous_const), diff_empty]
    rfl
  rw [h2] at h1
  rw [← h1, ← hX.covariance_eq, covariance_self (hX.measurable φ).aemeasurable,
    variance_of_integral_eq_zero (hX.measurable φ).aemeasurable (hX.centered φ)]

/-- The limit of the field, less its mean, on the cut-offs of `ψ`. -/
theorem exists_field_limit {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistOn upperHalfPlaneOpens} {u0 : ℂ → ℝ} {C : ℝ}
    (hu : ContinuousOn u0 H) (hub : ∀ y ∈ H, |u0 y| ≤ C)
    (hX : IsZBGFFProcess upperHalfPlaneOpens (fun φ o => h o φ - ∫ y, u0 y * φ y) P)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∃ (Y : Ω → ℝ) (ns : ℕ → ℕ), Measurable Y ∧ StrictMono ns ∧
      ∀ᵐ o ∂P, Tendsto (fun k => h o (cutTest (ns k) ψ hψ hψc) - ∫ y, u0 y * cutUp (ns k) ψ y)
        atTop (𝓝 (Y o)) := by
  have hHm : MeasurableSet H := (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  obtain ⟨M, hM⟩ := hψc.exists_bound_of_continuous hψ.continuous
  obtain ⟨R, hR⟩ := hψc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hv : Continuous (fun _ : ℝ => (0 : ℝ)) := continuous_const
  have hF : FlowTest (fun _ => 0) 0 ψ M (max R 0) := by
    refine ⟨hψ.continuous, fun y => (Real.norm_eq_abs _ ▸ hM y), fun y hy => ?_,
      fun y hy hn => ?_, le_max_right _ _⟩
    · exact (mem_closedBall_zero_iff.1 (hR (subset_closure hy))).trans (le_max_left _ _)
    · rw [QuantumZipper.RS.fwdHull_zero_eq_empty hv, diff_empty] at hn
      exact absurd hy hn
  set c : ℕ → TestOn upperHalfPlaneOpens := fun n => cutTest n ψ hψ hψc with hc
  have hi : ∀ n, Integrable (fun y => u0 y * c n y) := fun n => by
    have hsub : tsupport (c n : ℂ → ℝ) ⊆ H := (c n).tsupport_subset
    have hk : IsCompact (tsupport (c n : ℂ → ℝ)) := (c n).hasCompactSupport
    have hon : IntegrableOn (fun y => u0 y * c n y) (tsupport (c n : ℂ → ℝ)) :=
      ((hu.mono hsub).mul (c n).contDiff.continuous.continuousOn).integrableOn_compact hk
    refine hon.integrable_of_forall_notMem_eq_zero fun y hy => ?_
    rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  have hdiff : ∀ m n o, (h o (c m) - ∫ y, u0 y * c m y) - (h o (c n) - ∫ y, u0 y * c n y)
      = h o (c m - c n) - ∫ y, u0 y * (c m - c n : TestOn upperHalfPlaneOpens) y := by
    intro m n o
    have e : (fun y => u0 y * (c m - c n : TestOn upperHalfPlaneOpens) y)
        = fun y => u0 y * c m y - u0 y * c n y := by
      funext y
      rw [← mul_sub]; rfl
    rw [e, integral_sub (hi m) (hi n), map_sub]
    ring
  refine exists_ae_limit_of_sq (X := fun n o => h o (c n) - ∫ y, u0 y * cutUp n ψ y)
    (fun n => (integral_sq_zbgff hX (c n)).1) fun ε hε => ?_
  obtain ⟨N, hN⟩ := tendsto_energy_cutUp_sub hψ hF hv le_rfl ε hε
  refine ⟨N, fun m hm n hn => ?_⟩
  have e1 : ∫ o, ((h o (c m) - ∫ y, u0 y * c m y) - (h o (c n) - ∫ y, u0 y * c n y)) ^ 2 ∂P
      = loewnerGreenEnergy (rpath (0 : ℝ≥0 → ℝ)) (0 : ℝ≥0) (c m - c n) := by
    simp_rw [hdiff]
    exact (integral_sq_zbgff hX (c m - c n)).2
  have hcoe : ⇑(c m - c n) = fun y => (-1) * cutUp n ψ y + cutUp m ψ y := by
    funext y
    show cutUp m ψ y - cutUp n ψ y = _
    ring
  have hF2 : FlowTest (fun _ => 0) 0 (c m - c n : TestOn upperHalfPlaneOpens) (|(-1 : ℝ)| * M + M)
      (max R 0) := by
    rw [hcoe]
    exact (hF.cutUp n hψ).lin (hF.cutUp m hψ) (-1)
  have e2 : loewnerGreenEnergy (rpath (0 : ℝ≥0 → ℝ)) (0 : ℝ≥0) (c m - c n)
      = flowPair (fun _ => 0) 0 (c m - c n : TestOn upperHalfPlaneOpens)
          (c m - c n : TestOn upperHalfPlaneOpens) := by
    rw [NNReal.coe_zero]
    exact loewnerGreenEnergy_eq_flowPair _ hF2
  show ∫ o, ((h o (c m) - ∫ y, u0 y * c m y) - (h o (c n) - ∫ y, u0 y * c n y)) ^ 2 ∂P < ε
  rw [e1, e2, hcoe]
  exact hN n hn m hm

end IGBlueprint.PrintedIV.R4A
