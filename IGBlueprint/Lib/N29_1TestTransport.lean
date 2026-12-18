import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N29_1BankCovTransport
import SupercriticalConformalCovariance.Reversal.Inverse

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open TopologicalSpace (Opens)

namespace IGBlueprint.Lib.N29_1
open IGBlueprint LQGMetric SupercriticalConformalCovariance
open SupercriticalConformalCovariance.ZBConformal SupercriticalConformalCovariance.Reversal

/-- A compactly supported test inside the image of the later reciprocal chart
can be pulled back into that chart. The area Jacobian fixes its mass and
field evaluation, and restriction and conformal covariance bound its variance. -/
theorem transport_old_test {U V : Window} {G : ℂ → ℂ}
    (hU : Bornology.IsBounded (points U)) (hd : DifferentiableOn ℂ G (points V))
    (hi : InjOn G (points V)) (hm : MapsTo G (points V) (points U))
    (ψ : Test U) (hs : tsupport (ψ : ℂ → ℝ) ⊆ G '' points V) :
    ∃ φ : Test V, (∀ w, φ w = (points V).indicator (fun z => ‖deriv G z‖^2*ψ (G z)) w) ∧
      mass φ = mass ψ ∧
      (∀ (b : ℂ → ℝ), ContinuousOn b (points V) → ∀ H : Fld U,
        pullAdd V G b H φ = H ψ + ∫ w, b w*φ w) ∧
      (∀ a : ℂ → ℝ, ∫ w, a (G w)*φ w = ∫ z, a z*ψ z) ∧
      greenCov (points V) φ φ ≤ greenCov (points U) ψ ψ := by
  let W : Window := ⟨G '' points V, SmallGammaGeodesics.CC.isOpen_image_conf V.isOpen hd hi⟩
  have hWU : W ≤ U := image_subset_iff.2 hm
  have hbij : IsConformalBijection G V W := ⟨hd,hi.bijOn_image⟩
  let χ : Test W := ⟨(ψ : ℂ → ℝ),ψ.contDiff,ψ.hasCompactSupport,hs⟩
  let φ := confPushTest (inverse_conformal hbij) χ
  have hval : (φ : ℂ → ℝ) = SmallGammaGeodesics.CC.confPullFun G (points V) χ :=
    confPushTest_inverse_eq_confPullFun hbij χ
  have hf (w : ℂ) : φ w = (points V).indicator (fun z => ‖deriv G z‖^2*ψ (G z)) w := by
    rw [show φ w = (φ : ℂ → ℝ) w from rfl,hval]
    rfl
  have hχ : confPushTest hbij φ = χ := confPushTest_inverse_right hbij χ
  have hInt (a : ℂ → ℝ) : (∫ w, a (G w)*φ w) = ∫ z, a z*ψ z := by
    have h := integral_mul_confPushTest hbij φ a
    rw [hχ] at h
    exact h.symm
  have hmass : mass φ = mass ψ := by
    simpa only [mass,one_mul] using hInt (fun _ => 1)
  have hpair (b : ℂ → ℝ) (hb : ContinuousOn b (points V)) (H : Fld U) :
      pullAdd V G b H φ = H ψ + ∫ w, b w*φ w := by
    obtain ⟨P,hPs,hPv,hPi,hPj⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm hb
    have he : P φ = ψ := by
      ext z
      by_cases hz : z ∈ G '' points V
      · obtain ⟨w,hw,rfl⟩ := hz
        have h := hPj φ w hw
        rw [hf w,indicator_of_mem hw] at h
        exact mul_right_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2
          (QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hw))) (by rwa [mul_comm (‖deriv G w‖^2)] at h)
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hPs φ h)),
          image_eq_zero_of_notMem_tsupport (fun h => hz (hs h))]
    rw [hPv,he]
  have hAdU : ZBAdmissible U := zbAdmissible_of_isBounded hU
  have hAdW : ZBAdmissible W := zbAdmissible_of_isBounded (hU.subset hWU)
  have hvar : greenCov (points V) φ φ ≤ greenCov (points U) ψ ψ := by
    change QuantumZipper.zeroGFFTestCov V φ φ ≤ QuantumZipper.zeroGFFTestCov U ψ ψ
    rw [← zeroGFFTestCov_conformal hbij φ φ,hχ]
    exact zeroGFFTestCov_self_mono hWU hAdW hAdU χ ψ rfl
  exact ⟨φ,hf,hmass,hpair,hInt,hvar⟩

end IGBlueprint.Lib.N29_1
