import IGBlueprint.Lib.ExtYuFaces
import IGBlueprint.Lib.N9_5M
import IGBlueprint.Lib.N4_6Unzip
import InteractingSLE.Spec.Restart.DomainMarkovMean
import InteractingSLE.Spec.Coupling.MartMeans2Sub
import InteractingSLE.Spec.Coupling.SafeEnergy

/-!
# Characteristic functions read in a pocket

The field given the union, tested in the component left of a `Scene`, becomes in the coordinates `F` the
characteristic function `cfAt` of the coupling with the driver of the curve in the chart.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric MeasureTheory
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv logDerivFwd IsForwardSol chiC zeroGFFTestCov)
open LQGMetric (DistOn TestOn)
open scoped Real NNReal

namespace IGBlueprint.Lib.ExtYu

open InteractingSLE

namespace Scene

variable {W V : ℝ → ℝ} {s T : ℝ} {E E' Λ : Set ℂ} {F A : ℂ → ℂ} (S : Scene W s E V T E' Λ F A)
include S

/-- The field in the coordinates `F`, tested against `ψ`. -/
theorem coordField_apply (σ : ℝ) (g : HField) (ψ : HTest) :
    coordField hWin F (fun z => (A z).im) σ g ψ =
      g (Chart.pushTest S.isConformal_read ψ) - σ * ∫ z, (A z).im * ψ z := by
  have hc := S.isConformal_read
  have hd0 : ∀ z ∈ points hWin, deriv F z ≠ 0 := fun z hz h0 => by
    have := S.log.2 z hz; rw [h0] at this; exact Complex.exp_ne_zero _ this
  have hac : ContinuousOn (fun z => (A z).im) H := Complex.continuous_im.comp_continuousOn S.log.1.continuousOn
  have hlift : ∀ w ∈ H, (readChart F A).2.2 ((readChart F A).2.1 w) = -(A w).im := fun w hw => by
    simp only [readChart]; rw [S.inv_F hw]
  have hℓ : LocallyIntegrableOn (fun w => (readChart F A).2.2 ((readChart F A).2.1 w)) H :=
    (hac.neg.congr hlift).locallyIntegrableOn QuantumZipper.isOpen_H.measurableSet
  have hpush : ∀ φ : HTest, tsupport (Chart.pushTest hc φ) ⊆ F '' points hWin := fun φ => by
    have h1 := Chart.tsupport_pushTest_subset hc φ
    rw [hc.coe_dom] at h1
    exact h1
  have hval : ∀ (φ : HTest), ∀ z ∈ points hWin, Chart.pushTest hc φ (F z) * ‖deriv F z‖ ^ 2 = φ z := by
    intro φ z hz
    have hfz : F z ∈ (readChart F A).dom := hc.inv_mem_dom hz
    rw [Chart.pushTest_apply_of_mem hc φ hfz]
    have e1 : (readChart F A).1 (F z) = z := hc.2.2 z hz
    have e2 : deriv (readChart F A).1 (F z) = (deriv F z)⁻¹ :=
      (SmallGammaGeodesics.CC.hasDerivAt_leftInv QuantumZipper.isOpen_H S.hFd S.injH (fun w hw => S.inv_F hw)
        ⟨z, hz, rfl⟩).deriv.trans (by rw [S.inv_F hz])
    rw [e1, e2, norm_inv]
    have hn : ‖deriv F z‖ ≠ 0 := norm_ne_zero_iff.2 (hd0 z hz)
    field_simp
  have hT : PullAdd (V := hWin) F (fun z => -σ * (A z).im) g (Chart.chartTransport hc 1 0 σ g) := by
    intro φ
    refine ⟨Chart.pushTest hc φ, hpush φ, hval φ, ?_⟩
    rw [Chart.chartTransport_apply hc hℓ, one_mul, zero_mul, add_zero, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    by_cases hw : w ∈ H
    · rw [hlift w hw]; ring
    · rw [image_eq_zero_of_notMem_tsupport fun h => hw (φ.tsupport_subset h)]; ring
  obtain ⟨P, hPs, hPv, hPe⟩ := Classical.epsilon_spec ⟨_, hT⟩ ψ
  have he : P = Chart.pushTest hc ψ := N9_5.push_unique hd0 ψ hPs (hpush ψ) hPv (hval ψ)
  have h1 : coordField hWin F (fun z => (A z).im) σ g ψ = g P + ∫ z, -σ * (A z).im * ψ z := hPe
  rw [h1, he, sub_eq_add_neg, ← neg_mul, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only; ring

/-- **The characteristic function in the coordinates `F`.** -/
theorem char_transport {Ω : Type} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {h : Ω → HField} {κ : ℝ} {G : ℂ → ℝ}
    (hG : ContinuousOn G H)
    (hcf : ∀ φ : HTest, tsupport φ ⊆ ((readChart F A).loewner V T).dom →
      ∫ ω', Complex.exp (Complex.I * (h ω' φ : ℂ)) ∂μ =
        Complex.exp (Complex.I * ((∫ z, (G (((readChart F A).loewner V T).1 z) -
          chiC κ * ((readChart F A).loewner V T).2.2 z) * φ z : ℝ) : ℂ)) *
          ((Real.exp (-(1 / 2) * zeroGFFTestCov ((readChart F A).loewner V T).dom φ φ) : ℝ) : ℂ))
    {ψ : HTest} (hψ : Disjoint (tsupport ψ) (fwdHull V T)) :
    ∫ ω', Complex.exp (Complex.I * (coordField hWin F (fun z => (A z).im) (chiC κ) (h ω') ψ : ℂ)) ∂μ =
      Complex.exp (Complex.I * ((∫ z, couplingMean κ V T G z * ψ z : ℝ) : ℂ) -
        ((loewnerGreenEnergy V T ψ : ℝ) : ℂ) / 2) := by
  have hc := S.isConformal_read
  have hψH : tsupport ψ ⊆ H := ψ.tsupport_subset
  have hψK : tsupport ψ ⊆ H \ fwdHull V T := fun z hz => ⟨hψH hz, Set.disjoint_left.1 hψ hz⟩
  have hU := QuantumZipper.FwdHolo.isOpen_compl_fwdHull S.hV S.hT
  have hsupp : tsupport (Chart.pushTest hc ψ) ⊆ (((readChart F A).loewner V T).dom : Set ℂ) := by
    rw [S.dom_chart]
    exact InteractingSLE.Chart.IsConformal.tsupport_pushTest_subset_image (O := ⟨_, hU⟩) hc sdiff_subset ψ hψK
  have hcov : zeroGFFTestCov (((readChart F A).loewner V T).dom : Set ℂ) (Chart.pushTest hc ψ) (Chart.pushTest hc ψ) =
      loewnerGreenEnergy V T ψ := by
    rw [S.dom_chart, InteractingSLE.Coupling.loewnerGreenEnergy_eq_zeroGFFTestCov S.hV S.hV0 S.hT ψ hψ]
    exact Restart.DomainMarkov.Mean.zeroGFFTestCov_pushTest_of_subset hc hU sdiff_subset hψK
  simp_rw [S.coordField_apply]
  have e1 : ∀ ω', Complex.exp (Complex.I * ((h ω' (Chart.pushTest hc ψ) - chiC κ * ∫ z, (A z).im * ψ z : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (h ω' (Chart.pushTest hc ψ) : ℂ)) *
        Complex.exp (-(Complex.I * ((chiC κ * ∫ z, (A z).im * ψ z : ℝ) : ℂ))) := fun ω' => by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [e1]
  rw [integral_mul_const, hcf _ hsupp, hcov, Chart.integral_mul_pushTest hc ψ]
  have hf : ContinuousOn (fun w => (A w).im) H := Complex.continuous_im.comp_continuousOn S.log.1.continuousOn
  have hm : ContinuousOn (fun w => couplingMean κ V T G w) (H \ fwdHull V T) := by
    unfold couplingMean
    exact (hG.comp (QuantumZipper.FwdHolo.differentiableOn_fwdMap S.hV S.hT).continuousOn fun z hz =>
      QuantumZipper.FwdHolo.mapsTo_fwdMap S.hV S.hT hz).sub
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn
        (isDerivLog_fwdMap S.hV S.hT).1.continuousOn))
  have e2 : ∫ w, (G (((readChart F A).loewner V T).1 ((readChart F A).2.1 w)) -
      chiC κ * ((readChart F A).loewner V T).2.2 ((readChart F A).2.1 w)) * ψ w =
      (∫ z, couplingMean κ V T G z * ψ z) + chiC κ * ∫ z, (A z).im * ψ z := by
    rw [← integral_const_mul, ← integral_add (WholeField.integrable_mul_testOn hm ψ hψK)
      ((WholeField.integrable_mul_testOn hf ψ hψH).const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ H
    · simp only [Chart.loewner, readChart, couplingMean]; rw [S.inv_F hw]; ring
    · simp only; rw [image_eq_zero_of_notMem_tsupport fun h => hw (hψH h)]; ring
  rw [e2, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast; ring

end Scene

end IGBlueprint.Lib.ExtYu
