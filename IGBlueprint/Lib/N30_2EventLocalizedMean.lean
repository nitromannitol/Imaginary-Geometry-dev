import IGBlueprint.Lib.N30_2SupportedMean
import IGBlueprint.Lib.N30_2EventProjection
import IGBlueprint.Lib.N30_2BoundaryGaussian
import IGBlueprint.Lib.N30_2MultiplierRiesz
import IGBlueprint.Lib.N30_2ZeroBoundaryIso

/-! The actual Greenian GFF's cutoff conditional mean is supported
energy on each event on which the corresponding interior Dirichlet
noise has conditional expectation zero. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm

namespace IGBlueprint.Lib.N30_2EventLocalizedMean

open N30_2BoundaryHilbertSchmidt N30_2BoundaryGaussian N30_2CompletedMultiplier N30_2MultiplierRiesz
open N30_2ZeroBoundaryIso N30_2ConditionalProjection N30_2SupportedMean N30_2EventProjection

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {U : TopologicalSpace.Opens ℂ} {h : Ω → DistOn U}

/-- The conditional zero test on smooth interior Dirichlet noise
extends to the entire supported completed energy subspace. -/
theorem zero_condExp_supported_on (hh : IsZeroBoundaryGFF U h μ) (hU : ZBAdmissible U) {B : Set ℂ}
    {G : MeasurableSpace Ω} (hG : G ≤ mΩ) {s : Set Ω}
    (hz : ∀ f : zsSub U, tsupport f.1 ⊆ B → condExp G μ (fun ω => h ω (cmTestOn f)) =ᵐ[μ.restrict s] 0)
    (v : supportedEnergy U B) : letI := mΩ; condExp G μ (fun ω => zbIso hh hU v.1 ω) =ᵐ[μ.restrict s] 0 := by
  letI := mΩ
  let X := zbIso hh hU
  have hc : IsClosed {w : gradClosure U (zeroSpace U) | condExp G μ (fun ω => X w ω) =ᵐ[μ.restrict s] 0} :=
    isClosed_condExp_zero_on X hG s
  have hv := v.2
  unfold supportedEnergy at hv
  rw [← SetLike.mem_coe,Submodule.topologicalClosure_coe] at hv
  refine closure_minimal ?_ hc hv
  rintro _ ⟨f,hf,rfl⟩
  have hfsupp : tsupport f.1 ⊆ B := fun z hz => ((show f.1 ∈ zeroSpace ((U : Set ℂ) ∩ B) from hf).2.2 hz).2
  have hae : (fun ω => X (gradLin U f) ω) =ᵐ[μ] fun ω => h ω (cmTestOn f) := by
    dsimp only [X]
    rw [zbIso_gradLin]
    exact (memLp_eval hh (cmTestOn f)).coeFn_toLp
  have hcR : condExp G μ (fun ω => X (gradLin U f) ω) =ᵐ[μ.restrict s]
      condExp G μ (fun ω => h ω (cmTestOn f)) := ae_restrict_of_ae (condExp_congr_ae (m := G) hae)
  exact hcR.trans (hz f hfsupp)

/-- The actual cutoff of the scalar germ conditional mean is represented
by an element of the supported completed energy space, simultaneously
for every fixed compact test almost surely. -/
theorem exists_cutoff_condMean_on (hh : IsZeroBoundaryGFF U h μ) (hUne : (U : Set ℂ).Nonempty)
    (hU : ZBAdmissible U) {B : TopologicalSpace.Opens ℂ} {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψB : tsupport ψ ⊆ B)
    (hψgradK : HasCompactSupport (fderiv ℝ ψ)) {P : ℝ} (hP : 0 ≤ P) (hvalψ : ∀ z, |ψ z| ≤ P)
    {G : MeasurableSpace Ω} (hG : G ≤ mΩ) {s : Set Ω}
    (hz : ∀ f : zsSub U, tsupport f.1 ⊆ B → condExp G μ (fun ω => h ω (cmTestOn f)) =ᵐ[μ.restrict s] 0) :
    ∃ M : Ω → supportedEnergy U (B : Set ℂ), ∀ φ : TestOn U,
      (fun ω => ⟪testVector φ,(M ω).1⟫) =ᵐ[μ.restrict s] condExp G μ (fun ω => h ω (cutoffTest ψ hψ φ)) := by
  letI := mΩ
  let S := supportedEnergy U (B : Set ℂ)
  let H := Sᗮ
  let X := zbIso hh hU
  let XH := X.comp H.subtypeₗᵢ
  let A := (mulGrad U ψ hψ).comp H.subtypeL
  have hS : IsClosed (S : Set (gradClosure U (zeroSpace U))) := by
    dsimp only [S,supportedEnergy]
    exact Submodule.isClosed_topologicalClosure _
  have hHS0 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (w : Fin m → H), Orthonormal ℝ w → ∑ i, ‖A (w i)‖^2 ≤ C :=
    cutoff_hilbertSchmidt (U := U) (B := B) hUne hU hψ hψB hψgradK hP hvalψ
  obtain ⟨C,hC,hHS⟩ := hHS0
  have hA (v : H) : A v ∈ S := cutoff_range_supported hUne hU hψ hψB hψgradK hP hvalψ v.1
  obtain ⟨M,hM⟩ := exists_supported_condMean XH A S hS hA hC hHS G
  refine ⟨M,fun φ => ?_⟩
  have htest : A.adjoint (testVector φ) = H.subtypeL.adjoint (testVector (cutoffTest ψ hψ φ)) := by
    have hmul : (mulGrad U ψ hψ).adjoint (testVector φ) = testVector (cutoffTest ψ hψ φ) :=
      adjoint_mulGrad_test hUne hU hψ hψgradK hP hvalψ φ
    exact adjoint_restrict_apply (mulGrad U ψ hψ) H _ _ hmul
  have hMφ := hM (testVector φ)
  rw [htest] at hMφ
  have hzero (v : S) : condExp G μ (fun ω => X v.1 ω) =ᵐ[μ.restrict s] 0 := zero_condExp_supported_on hh hU hG hz v
  have hproj := condExp_orthogonal_component_on X S hS hzero (testVector (cutoffTest ψ hψ φ))
  have hae : (fun ω => X (testVector (cutoffTest ψ hψ φ)) ω) =ᵐ[μ]
      fun ω => h ω (cutoffTest ψ hψ φ) := by
    dsimp only [X,testVector]
    rw [zbIso_riesz]
    exact (memLp_eval hh (cutoffTest ψ hψ φ)).coeFn_toLp
  change (fun ω => ⟪testVector φ,(M ω).1⟫) =ᵐ[μ]
    condExp G μ (fun ω => X (H.subtypeL (H.subtypeL.adjoint (testVector (cutoffTest ψ hψ φ)))) ω) at hMφ
  change condExp G μ (fun ω => X (H.subtypeL (H.subtypeL.adjoint (testVector (cutoffTest ψ hψ φ)))) ω) =ᵐ[μ.restrict s]
    condExp G μ (fun ω => X (testVector (cutoffTest ψ hψ φ)) ω) at hproj
  have hMφR : (fun ω => ⟪testVector φ,(M ω).1⟫) =ᵐ[μ.restrict s]
      condExp G μ (fun ω => X (H.subtypeL (H.subtypeL.adjoint (testVector (cutoffTest ψ hψ φ)))) ω) := ae_restrict_of_ae hMφ
  have haeR : condExp G μ (fun ω => X (testVector (cutoffTest ψ hψ φ)) ω) =ᵐ[μ.restrict s]
      condExp G μ (fun ω => h ω (cutoffTest ψ hψ φ)) := ae_restrict_of_ae (condExp_congr_ae (m := G) hae)
  exact hMφR.trans (hproj.trans haeR)

end IGBlueprint.Lib.N30_2EventLocalizedMean
