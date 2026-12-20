import IGBlueprint.Lib.N21_1DiskKilled
import InteractingSLE.Spec.Sec7.LocalExtICov
import QuantumZipper.Proofs.GFF.K3.DisjointUnion

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open QuantumZipper QuantumZipper.K3 LQGMetric SupercriticalConformalCovariance
open SupercriticalConformalCovariance.ZBConformal

/-- Covariance transport of ambient tests on an arbitrary open
subdomain of a conformal chart. The tests may meet its boundary. -/
theorem covariance_conformal_subdomain {U V O Q : TopologicalSpace.Opens ℂ} {g : ℂ → ℂ}
    (hg : IsConformalBijection g U V) (hO : (O:Set ℂ)⊆U)
    (hgo : IsConformalBijection g O Q) (φ ψ : Test U) :
    greenCov (points Q) (confPushTest hg φ) (confPushTest hg ψ)=greenCov (points O) φ ψ := by
  have hfin (ρ : Test U) : IsFiniteMeasure (testMeasPos ρ) ∧ IsFiniteMeasure (testMeasNeg ρ) :=
    ⟨(isGoodMeas_withDensity ρ.continuous ρ.hasCompactSupport).1,
      (isGoodMeas_withDensity ρ.continuous.neg ρ.hasCompactSupport.neg).1⟩
  have hfin' (ρ : Test U) : IsFiniteMeasure (testMeasPos (confPushTest hg ρ)) ∧ IsFiniteMeasure (testMeasNeg (confPushTest hg ρ)) :=
    ⟨(isGoodMeas_withDensity (confPushTest hg ρ).continuous (confPushTest hg ρ).hasCompactSupport).1,
      (isGoodMeas_withDensity (confPushTest hg ρ).continuous.neg (confPushTest hg ρ).hasCompactSupport.neg).1⟩
  have := (hfin φ).1;have := (hfin φ).2;have := (hfin ψ).1;have := (hfin ψ).2
  have := (hfin' φ).1;have := (hfin' φ).2;have := (hfin' ψ).1;have := (hfin' ψ).2
  have hR (μ : Measure ℂ) {f : ℂ → ℝ} (hf : f∈zeroSpace Q) :
      ∫ y,f y ∂((μ.restrict U).map g)=∫ y,f y ∂((μ.restrict O).map g) := by
    have hmU : AEMeasurable g (μ.restrict U) := hg.1.continuousOn.aemeasurable U.isOpen.measurableSet
    have hmO : AEMeasurable g (μ.restrict O) := hgo.1.continuousOn.aemeasurable O.isOpen.measurableSet
    rw [integral_map hmU hf.1.continuous.aestronglyMeasurable,integral_map hmO hf.1.continuous.aestronglyMeasurable,
      ← integral_indicator U.isOpen.measurableSet,← integral_indicator O.isOpen.measurableSet]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    by_cases hx : x∈(O:Set ℂ)
    · simp [hx,hO hx]
    by_cases hxU : x∈(U:Set ℂ)
    · have hz : g x∉tsupport f := by
        intro h
        obtain ⟨y,hy,he⟩ := hgo.2.surjOn (hf.2.2 h)
        have he' := hg.2.injOn (hO hy) hxU he
        exact hx (he' ▸ hy)
      simp [hx,hxU,image_eq_zero_of_notMem_tsupport hz]
    · simp [hx,hxU]
  have hp (ρ : Test U) (f : ℂ → ℝ) (hf : f∈zeroSpace Q) :
      ∫ y,f y ∂testMeasPos (confPushTest hg ρ)=∫ y,f y ∂((testMeasPos ρ).restrict O |>.map g) :=
    (integral_pos_transport_measure hg ρ f hf.1.continuous).trans (hR _ hf)
  have hn (ρ : Test U) (f : ℂ → ℝ) (hf : f∈zeroSpace Q) :
      ∫ y,f y ∂testMeasNeg (confPushTest hg ρ)=∫ y,f y ∂((testMeasNeg ρ).restrict O |>.map g) :=
    (integral_neg_transport_measure hg ρ f hf.1.continuous).trans (hR _ hf)
  unfold greenCov zeroGFFTestCov points
  rw [InteractingSLE.Chart.dualCov_transport_zeroSpace hgo (hp φ) (hp ψ),
    InteractingSLE.Chart.dualCov_transport_zeroSpace hgo (hp φ) (hn ψ),
    InteractingSLE.Chart.dualCov_transport_zeroSpace hgo (hn φ) (hp ψ),
    InteractingSLE.Chart.dualCov_transport_zeroSpace hgo (hn φ) (hn ψ)]

/-- The tested covariance is additive across disjoint open pieces of
the original disk, including ambient tests supported across both. -/
theorem diskCovariance_union {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hUD : U⊆D) (hVD : V⊆D) (hd : Disjoint U V) (φ ψ : DiskTest) :
    greenCov (U∪V) φ ψ=greenCov U φ ψ+greenCov V φ ψ := by
  have hadm (ρ : DiskTest) : IsAdmissibleDual D (zeroSpace D) (testMeasPos ρ) ∧
      IsAdmissibleDual D (zeroSpace D) (testMeasNeg ρ) := by
    have h := diskWin_admissible ρ
    change IsAdmissibleDual (points dWin) (zeroSpace (points dWin)) (testMeasPos ρ) ∧
      IsAdmissibleDual (points dWin) (zeroSpace (points dWin)) (testMeasNeg ρ) at h
    rwa [points_diskWin] at h
  have hdc (μ ν : Measure ℂ) (hμ : IsAdmissibleDual D (zeroSpace D) μ)
      (hν : IsAdmissibleDual D (zeroSpace D) ν) :
      dualCov (U∪V) (zeroSpace (U∪V)) μ ν = dualCov U (zeroSpace U) μ ν+dualCov V (zeroSpace V) μ ν := by
    have hadd := IsAdmissibleDual.add (isDNSpace_zeroSpace D) hμ hν
    have hf (m : Measure ℂ) (hm : IsAdmissibleDual D (zeroSpace D) m) :
        dualNormSq U (zeroSpace U) m≠⊤ ∧ dualNormSq V (zeroSpace V) m≠⊤ :=
      ⟨(lt_of_le_of_lt (dualNormSq_zeroSpace_mono hU hUD) hm.2.2).ne,
        (lt_of_le_of_lt (dualNormSq_zeroSpace_mono hV hVD) hm.2.2).ne⟩
    unfold dualCov
    simp only [dualNormSq_union_of_disjoint hU hV hd,
      ENNReal.toReal_add (hf (μ+ν) hadd).1 (hf (μ+ν) hadd).2,
      ENNReal.toReal_add (hf μ hμ).1 (hf μ hμ).2,
      ENNReal.toReal_add (hf ν hν).1 (hf ν hν).2]
    ring
  unfold greenCov zeroGFFTestCov
  rw [hdc _ _ (hadm φ).1 (hadm ψ).1,hdc _ _ (hadm φ).1 (hadm ψ).2,
    hdc _ _ (hadm φ).2 (hadm ψ).1,hdc _ _ (hadm φ).2 (hadm ψ).2]
  ring

end IGBlueprint.Lib.N21_1Pair
