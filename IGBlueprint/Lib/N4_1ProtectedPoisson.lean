import IGBlueprint.Lib.N4_1ProtectedMean
import IGBlueprint.Lib.N4_1AmbientIntegralCut

/-! Read the positive blueprint Poisson coefficient directly from the
actual singleton-protected martingale, with the sign of the tested
conditional means. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE InteractingSLE.Coupling
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Integrand N2_2Avg

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ}

theorem ambient_isIntegrand_neg {g : Ω → ℝ → ℝ} {K : ℝ} (hg : IsIntegrand F g K) :
    IsIntegrand F (fun ω u => -g ω u) K := by
  refine ⟨fun ω => (hg.memLp ω).neg,fun ω => ?_,fun n i => ?_⟩
  · simpa only [neg_sq] using hg.bound ω
  · have he : (fun ω => avgB n (fun u => -g ω u) i) = fun ω => -avgB n (g ω) i := by
      funext ω
      unfold avgB
      rw [intervalIntegral.integral_neg,neg_div]
    rw [he]
    exact (hg.adapted n i).neg

theorem ambient_predSum_neg (Y : ℝ≥0 → Ω → ℝ) (g : Ω → ℝ → ℝ) (n : ℕ) (ω : Ω) :
    predSum Y (fun ω u => -g ω u) n ω = -predSum Y g n ω := by
  unfold predSum elemSum coef
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  unfold avgB
  rw [intervalIntegral.integral_neg,neg_div,neg_mul]

variable {q : ℝ} {w : Word} {P : Measure Ω} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
  {φ : ℂ → ℝ} {σ : Ω → ℝ≥0} {G : Set Ω} {δ R N : ℝ} {z : ℂ}

theorem protected_poisson_eq {ω : Ω} (hω : ω ∈ G) (hG : G ⊆ goodSet P X)
    {u : ℝ} (hu : 0 ≤ u) (hlt : ENNReal.ofReal u < (σ ω:ℝ≥0∞)) :
    -thetaZ P X σ G z ω u = chordPoisson (X ω).toDrive u.toNNReal z := by
  rw [thetaZ,if_pos ⟨hω,hlt⟩,chordPoisson_eq_pkW X _ (hG hω) hu]

set_option maxHeartbeats 1000000 in
theorem protected_poisson_mean_predSum
    (hφ : tsupport φ ⊆ H) (hφc : HasCompactSupport φ)
    (hgood : ∀ ω ∈ G, IsGoodTest q w.xL w.xR w.ρL w.ρR (drvW X) (drvL w X) (drvR w X) B
      (drvζ X) φ σ δ R N ω)
    (hGsub : G ⊆ goodSet P X ∩ contSet P B) (hGae : ∀ᵐ ω ∂P, ω ∈ G)
    (hstop : IsStoppingTime (filt F P) (stopE σ)) (hGm : MeasurableSet[filt F P 0] G)
    (hδ : 0 < δ) (hC : SignedCoupling q w P F X B h) (hq : 0 < q) (hz : z ∈ tsupport φ)
    {m : ℝ} (hm : ∀ᵐ ω ∂P,
      couplingMean q (fun s : ℝ => drvW X s.toNNReal ω) 0 (uExt q w X ω 0) z = m) :
    IsIntegrand (filt F P) (fun ω u => -thetaZ P X σ G z ω u) ((2/δ)^2*(N.toNNReal:ℝ)) ∧
      TendstoInMeasure P (predSum (stoppedProcess (noiseC P B) (stopE σ))
        (fun ω u => -thetaZ P X σ G z ω u)) atTop
        (fun ω => m-couplingMean q (fun s : ℝ => drvW X s.toNNReal ω)
          ((σ ω:ℝ≥0):ℝ) (uExt q w X ω (σ ω)) z) := by
  haveI : IsProbabilityMeasure P := hC.1
  have hθ := protected_raw_theta_isIntegrand hφ hz hgood (fun ω hω => (hGsub hω).1) hδ hC hstop hGm
  obtain ⟨I,hI,hIL,hread⟩ := protected_raw_mean_predSum hφ hφc hgood hGsub hGae hstop hGm hδ hC hq hz hm
  have hY := isSqMart_noiseC hC hstop
  have hLim : TendstoInMeasure P (predSum (stoppedProcess (noiseC P B) (stopE σ)) (thetaZ P X σ G z)) atTop I :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
      (fun n => (hY.memLp_elemSum (hθ.adapted n) (hθ.abs_coef_le n)).aestronglyMeasurable) hI.aestronglyMeasurable hIL
  refine ⟨ambient_isIntegrand_neg hθ,?_⟩
  have hNeg := N21_1Pair.restart_tendstoInMeasure_sub
    (fun _ => aestronglyMeasurable_const (b := (0:ℝ)))
    (fun n => (hY.memLp_elemSum (hθ.adapted n) (hθ.abs_coef_le n)).aestronglyMeasurable)
    (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => tendsto_const_nhds)) hLim
  refine hNeg.congr_left (fun n => ae_of_all _ fun ω => ?_) |>.congr_right ?_
  · change 0-predSum _ _ n ω = _
    rw [zero_sub,ambient_predSum_neg]
  · filter_upwards [hread] with ω hω
    change 0-I ω = _
    rw [hω]
    ring

end IGBlueprint.Lib.N4_1
