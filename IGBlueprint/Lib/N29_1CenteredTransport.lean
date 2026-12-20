import IGBlueprint.Lib.N29_1CutBankCentered
import IGBlueprint.Lib.N29_1TransportTest

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal

namespace IGBlueprint.Lib.N29_1
open IGBlueprint N29_2 N21_3

/-- The actual real means in the two disk charts differ from their respective
harmonic disk restart means by their regular chart corrections. -/
theorem meanDisc_eq_harmonic_sub_correction {e : PlaneRay} (he : e.generated) (p : Seed) (s : ℝ)
    {z : ℂ} (hz : z ∈ points punctured) :
    meanDisc e p s z = (e.lifted p.ρ s).harmonic p.q p.C z-cutCorrection p e s z := by
  have hf := (N24_5Ray.atTip_of_generated he s).1
  rw [PlaneTurn.points_punctured] at hz
  rw [meanDisc_eq hf p hz]
  unfold PlaneRay.extMean cutCorrection
  rw [jCoord_chart hf hz]
  have hc : N21_3.chart (e.inv s) z = localCoord (e.inv s) z := rfl
  rw [hc]
  ring

/-- Pulling back an old mass-zero-centered reading into the later chart
changes it precisely by the full physical mean difference. -/
theorem centered_test_transport {p : Seed} {e : PlaneRay} (he : e.generated)
    (s : ℝ) (T : ℝ≥0) (H : PlaneField) (ψ : Test punctured)
    (hs : tsupport (ψ : ℂ → ℝ) ⊆ radialInv (e.inward s).W T '' points punctured) :
    let t := s+(T : ℝ)
    let G := radialInv (e.inward s).W T
    let χ := transferredTest punctured G ψ
    let K := cutExteriorField p e s H
    let K' := cutExteriorField p e t H
    let m := (e.lifted p.ρ s).harmonic p.q p.C
    let m' := (e.lifted p.ρ t).harmonic p.q p.C
    K' χ-(∫ z, m' z*χ z) = K ψ-(∫ z, m z*ψ z) -
      ∫ z, (meanDisc e p t z-meanDisc e p s (G z))*χ z := by
  intro t G χ K K' m m'
  have hW := inward_continuous he s T
  obtain ⟨hd,hi,hm⟩ := radialInv_punctured hW
  have hBound : Bornology.IsBounded (points punctured) := by
    rw [PlaneTurn.points_punctured]
    exact Metric.isBounded_ball.subset diff_subset
  obtain ⟨hχ,hM,hPair,hInt,hVar⟩ := transferredTest_spec hBound hd hi hm ψ hs
  let b := fun z => cutCorrection p e t z-cutCorrection p e s (G z)
  have hcs := cutCorrection_continuous he p s
  have hct := cutCorrection_continuous he p t
  have hb : ContinuousOn b (points punctured) := hct.sub (hcs.comp hd.continuousOn hm)
  have hStep : K' = pullAdd punctured G b K := cutExteriorField_step he p s T H
  have hm0 : ContinuousOn m (points punctured) := by
    rw [PlaneTurn.points_punctured]
    exact (harmonicOnNhd_harmonic _ _ _).continuousOn.mono diff_subset
  have hm1 : ContinuousOn m' (points punctured) := by
    rw [PlaneTurn.points_punctured]
    exact (harmonicOnNhd_harmonic _ _ _).continuousOn.mono diff_subset
  have hiM := N4_6FieldCompose.integrable_mul_test (hm0.comp hd.continuousOn hm) χ
  have hiM' := N4_6FieldCompose.integrable_mul_test hm1 χ
  have hiB := N4_6FieldCompose.integrable_mul_test hb χ
  have heq : (fun z => (meanDisc e p t z-meanDisc e p s (G z))*χ z) =
      fun z => (m' z*χ z-m (G z)*χ z)-b z*χ z := by
    funext z
    by_cases hz : z ∈ points punctured
    · rw [meanDisc_eq_harmonic_sub_correction he p t hz,meanDisc_eq_harmonic_sub_correction he p s (hm hz)]
      dsimp [m,m',b]
      ring
    · have h0 : χ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (χ.tsupport_subset h))
      simp [h0]
  have hPair' : pullAdd punctured G b K χ = K ψ+∫ z, b z*χ z := hPair b hb K
  have hSub₁ : (∫ z, m' z*χ z-m (G z)*χ z-b z*χ z) =
      (∫ z, m' z*χ z-m (G z)*χ z)-(∫ z, b z*χ z) := integral_sub (hiM'.sub hiM) hiB
  have hSub₂ : (∫ z, m' z*χ z-m (G z)*χ z) =
      (∫ z, m' z*χ z)-(∫ z, m (G z)*χ z) := integral_sub hiM' hiM
  rw [hStep,hPair',heq,hSub₁,hSub₂]
  have hh : (∫ z, m (G z)*χ z) = ∫ z, m z*ψ z := hInt m
  rw [← hh]
  ring

/-- The transported inverse-chart test integrates a physical old-point
quantity on the early disk by exact conformal substitution. -/
theorem transported_old_mean_integral {p : Seed} {e : PlaneRay} (he : e.generated)
    (s : ℝ) (T : ℝ≥0) (ψ : Test punctured)
    (hs : tsupport (ψ : ℂ → ℝ) ⊆ radialInv (e.inward s).W T '' points punctured) :
    let W := (e.inward s).W
    let G := radialInv W T
    let χ := transferredTest punctured G ψ
    let t := s+(T : ℝ)
    (∫ z, (meanDisc e p t z-meanDisc e p s (G z))*χ z) =
      ∫ z, (meanDisc e p t (radialMap W T z)-meanDisc e p s z)*ψ z := by
  intro W G χ t
  have hW := inward_continuous he s T
  obtain ⟨hd,hi,hm⟩ := radialInv_punctured hW
  have hBound : Bornology.IsBounded (points punctured) := by
    rw [PlaneTurn.points_punctured]
    exact Metric.isBounded_ball.subset diff_subset
  have h := (transferredTest_spec hBound hd hi hm ψ hs).2.2.2.1
    (fun z => meanDisc e p t (radialMap W T z)-meanDisc e p s z)
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change (meanDisc e p t z-meanDisc e p s (G z))*χ z =
    (meanDisc e p t (radialMap W T (G z))-meanDisc e p s (G z))*χ z
  by_cases hz : z ∈ points punctured
  · rw [PlaneTurn.points_punctured] at hz
    rw [show radialMap W T (G z) = z from (radialInv_spec hW hz.1).2]
  · have h0 : χ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (χ.tsupport_subset h))
    rw [h0,mul_zero,mul_zero]

/-- The test of a conformal inverse depends only on values of that inverse on
the source window. -/
theorem transferredTest_eqOn {U V : Window} {G G' : ℂ → ℂ} (h : EqOn G G' (points V))
    (ψ : Test U) : transferredTest V G ψ = transferredTest V G' ψ := by
  unfold transferredTest
  congr 1
  funext z
  by_cases hz : z ∈ points V
  · rw [indicator_of_mem hz,indicator_of_mem hz,h hz,
      (eventuallyEq_of_mem (V.isOpen.mem_nhds hz) fun w hw => h hw).deriv_eq]
  · rw [indicator_of_notMem hz,indicator_of_notMem hz]

end IGBlueprint.Lib.N29_1
