import IGBlueprint.Lib.N30_2EnergyTestFamily
import IGBlueprint.Lib.N30_2CountableCutoffs
import IGBlueprint.Lib.N26_1FinPlate
import IGBlueprint.Lib.N30_2Around
import Mathlib.Analysis.Complex.Harmonic.Analytic

/-!
# Node 30.4, energy away from the observed set: the source of a cut harmonic function

`exists_source`: let `u` be harmonic on an open `A ⊆ U` and `ψ` a smooth cutoff which vanishes off `A` and is constant off a
compact subset of `U`. Then `ψ u` has a smooth compact source `ρ`: the pairing of `ψ u` with `-Δf/2π` is the pairing of `f`
with `ρ`. `tv` is the Riesz vector of a test in the Dirichlet space of `U`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped Real RealInnerProductSpace

namespace IGBlueprint.Lib.N30_4FinEne

open IGBlueprint IGBlueprint.Lib.N26_1Fin QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
open N30_2MultiplierRiesz N30_2CompletedMultiplier N30_2PlateProjection

variable {U A : Window}

abbrev Sm (ψ : ℂ → ℝ) : Prop := ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ

theorem tv_inner (hne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) (φ : Test U) (f : zsSub (U : Set ℂ)) :
    ⟪testVector φ, gradLin U f⟫ = ∫ z, f.1 z * φ z :=
  inner_zbRiesz_gradFeat hU (hasPos hne) φ f.2

theorem tv_lap (hU : ZBAdmissible U) (f : zsSub (U : Set ℂ)) : testVector (cmTestOn f) = gradLin U f := by
  obtain ⟨Ω, _, P, h, hP, hG⟩ := GFFExist.exists_wholePlaneGFF
  exact Subtype.ext (zbRiesz_cmTestOn hG hU f)

theorem tv_sub (hne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) (φ χ : Test U) :
    testVector (φ - χ) = testVector φ - testVector χ := by
  refine ext_inner_right ℝ fun y => (denseRange_gradLin U).induction_on y ?_ fun f => ?_
  · exact isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  rw [inner_sub_left, tv_inner hne hU, tv_inner hne hU, tv_inner hne hU,
    ← integral_sub (integrable_mul φ f.2.1.continuous) (integrable_mul χ f.2.1.continuous)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show f.1 z * (φ z - χ z) = _
  ring

theorem tv_sq (hU : ZBAdmissible U) (φ : Test U) : ‖testVector φ‖ ^ 2 = greenCov (points U) φ φ := by
  rw [show greenCov (points U) φ φ = _ from zeroGFFTestCov_eq_inner hU φ φ, ← real_inner_self_eq_norm_sq]
  rfl

/-- Green's identity for two compact smooth functions. -/
theorem lap_symm (hne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) (f g : zsSub (U : Set ℂ)) :
    ∫ z, f.1 z * cmTestOn g z = ∫ z, g.1 z * cmTestOn f z := by
  rw [← tv_inner hne hU, ← tv_inner hne hU, tv_lap hU, tv_lap hU, real_inner_comm]

/-- A cutoff supported in `A` times a harmonic function on `A` is smooth. -/
theorem smooth_cut {A : Set ℂ} {u θ : ℂ → ℝ} (hu : Harmonic A u) (hθ : Sm θ) (hs : tsupport θ ⊆ A) :
    Sm fun z => θ z * u z := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ tsupport θ
  · exact hθ.contDiffAt.mul ((HarmonicAt.analyticAt (hu z (hs hz))).contDiffAt.of_le le_top)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with w hw
    show θ w * u w = 0
    rw [hw]; exact zero_mul _

/-- Off the support of the gradient of `ψ` the Laplacian commutes with `ψ`. -/
theorem negLap_mul_const {ψ f : ℂ → ℝ} (hψ : Sm ψ) {z : ℂ} (hz : z ∉ tsupport (fderiv ℝ ψ)) :
    negLap (fun w => ψ w * f w) z = ψ z * negLap f z := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (isClosed_tsupport (fderiv ℝ ψ)).isOpen_compl z hz
  have hc : ∀ w ∈ ball z r, ψ w = ψ z := fun w hw =>
    (convex_ball z r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (hψ.differentiable (by simp)).differentiableOn
      (fun y hy => by
        rw [fderivWithin_of_isOpen isOpen_ball hy]
        exact image_eq_zero_of_notMem_tsupport (hb hy)) hw (mem_ball_self hr)
  have he : (fun w => ψ w * f w) =ᶠ[𝓝 z] fun w => ψ z * f w := by
    filter_upwards [ball_mem_nhds z hr] with w hw
    rw [hc w hw]
  have hd : ∀ v, d2 (fun w => ψ w * f w) v z = ψ z * d2 f v z := fun v => by
    unfold d2
    have h1 : (fun w => fderiv ℝ (fun w => ψ w * f w) w v) =ᶠ[𝓝 z] fun w => ψ z * fderiv ℝ f w v := by
      filter_upwards [he.eventuallyEq_nhds] with w hw
      rw [hw.fderiv_eq]
      show fderiv ℝ (ψ z • f) w v = _
      rw [fderiv_const_smul_field]; rfl
    rw [h1.fderiv_eq]
    show fderiv ℝ (ψ z • fun y => fderiv ℝ f y v) z v = _
    rw [fderiv_const_smul_field]; rfl
  unfold negLap
  rw [hd, hd]; ring

/-- **The source of a cut harmonic function.** -/
theorem exists_source (hne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) (hAU : A ≤ U) {u ψ : ℂ → ℝ}
    (hu : Harmonic (points A) u) (hψ : Sm ψ) (hs : tsupport ψ ∩ points U ⊆ points A)
    (hc : HasCompactSupport (fderiv ℝ ψ)) (hcU : tsupport (fderiv ℝ ψ) ⊆ points U) :
    ∃ ρ : Test U, ∀ f : zsSub (U : Set ℂ), ∫ z, (ψ z * u z) * cmTestOn f z = ∫ z, f.1 z * ρ z := by
  have hSA : tsupport (fderiv ℝ ψ) ⊆ points A := fun z hz => hs ⟨tsupport_fderiv_subset ℝ hz, hcU hz⟩
  obtain ⟨η, -, hη⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D := A) hc.isCompact hSA
  let v : zsSub (U : Set ℂ) := ⟨fun z => η z * u z, smooth_cut hu η.contDiff η.tsupport_subset,
    η.hasCompactSupport.mul_right, (tsupport_mul_subset_left.trans η.tsupport_subset).trans hAU⟩
  refine ⟨cmTestOn (testMul U ψ hψ v) - cutoffTest ψ hψ (cmTestOn v), fun f => ?_⟩
  set F := testMul U ψ hψ f with hF
  have hFA : tsupport F.1 ⊆ points A := fun z hz =>
    hs ⟨tsupport_mul_subset_left hz, f.2.2.2 (tsupport_mul_subset_right hz)⟩
  -- the harmonic function does not see the Laplacian of `ψ f`
  have h1 : ∫ z, u z * cmTestOn F z = 0 :=
    HarmLoc.integral_mul_cmTest_of_harmonic A.isOpen hu (zsTest F.2) hFA
  have hL : ∀ g : zsSub (U : Set ℂ), ∀ z, cmTestOn g z = negLap g.1 z := fun g z => cmTestOn_eq_negLap g z
  -- the commutator lives where `η = 1`
  have h2 : ∀ z, (ψ z * u z) * cmTestOn f z - u z * cmTestOn F z =
      (testMul U ψ hψ v).1 z * cmTestOn f z - v.1 z * cmTestOn F z := fun z => by
    show _ = ψ z * (η z * u z) * _ - η z * u z * _
    by_cases hz : z ∈ tsupport (fderiv ℝ ψ)
    · rw [show η z = 1 from hη hz]; ring
    · rw [hL F, hL f, show negLap F.1 z = ψ z * negLap f.1 z from negLap_mul_const hψ hz]; ring
  have hint : Integrable fun z => u z * cmTestOn F z := by
    have hsm : tsupport (cmTestOn F : ℂ → ℝ) ⊆ tsupport F.1 := by
      refine closure_minimal (fun z hz => ?_) (isClosed_tsupport _)
      by_contra hzF
      refine hz ?_
      rw [hL F]
      have h0 := notMem_tsupport_iff_eventuallyEq.1 hzF
      have hd : ∀ w, d2 F.1 w z = 0 := fun w => by
        unfold d2
        have h3 : (fun y => fderiv ℝ F.1 y w) =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [h0.eventuallyEq_nhds] with y hy
          rw [hy.fderiv_eq]
          show fderiv ℝ (fun _ => (0 : ℝ)) y w = 0
          simp
        rw [h3.fderiv_eq]; simp
      unfold negLap
      rw [hd, hd]; simp
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport F.1)
      (ContinuousOn.integrableOn_compact F.2.2.1.isCompact ?_) fun z hz => ?_
    · exact ContinuousOn.mul (fun z hz => (hu z (hFA hz)).1.continuousAt.continuousWithinAt)
        (cmTestOn F).continuous.continuousOn
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (hsm h), mul_zero]
  have i1 : Integrable fun z => (testMul U ψ hψ v).1 z * cmTestOn f z :=
    integrable_mul _ (testMul U ψ hψ v).2.1.continuous
  have i2 : Integrable fun z => v.1 z * cmTestOn F z := integrable_mul _ v.2.1.continuous
  have h3 : ∫ z, (ψ z * u z) * cmTestOn f z =
      (∫ z, (testMul U ψ hψ v).1 z * cmTestOn f z) - ∫ z, v.1 z * cmTestOn F z := by
    have i3 : Integrable fun z => (ψ z * u z) * cmTestOn f z := by
      refine ((i1.sub i2).add hint).congr (ae_of_all _ fun z => ?_)
      have := h2 z
      simp only [Pi.add_apply, Pi.sub_apply]
      linarith
    rw [← integral_sub i1 i2, ← sub_zero (∫ z, (ψ z * u z) * cmTestOn f z), ← h1, ← integral_sub i3 hint]
    exact integral_congr_ae (ae_of_all _ h2)
  rw [h3, lap_symm hne hU _ f, lap_symm hne hU v F,
    ← integral_sub (integrable_mul _ f.2.1.continuous) (integrable_mul _ F.2.1.continuous)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show f.1 z * cmTestOn (testMul U ψ hψ v) z - ψ z * f.1 z * cmTestOn v z =
    f.1 z * (cmTestOn (testMul U ψ hψ v) z - ψ z * cmTestOn v z)
  ring

end IGBlueprint.Lib.N30_4FinEne
