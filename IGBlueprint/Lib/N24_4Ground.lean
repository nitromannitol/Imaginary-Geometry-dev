import IGBlueprint.Lib.N4_5O

/-! Put every grounded covariance in the single Hilbert space of gradients
on the plane. Measures can charge the complement of the open domain. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology QuantumZipper QuantumZipper.K3
open scoped RealInnerProductSpace ENNReal
namespace IGBlueprint.Lib.N24_4

theorem ground_space (U : Set ℂ) : IsDNSpace univ (zeroSpace U) where
  smooth := (isDNSpace_zeroSpace U).smooth
  energy f hf := (isDNSpace_zeroSpace univ).energy f ⟨hf.1,hf.2.1,subset_univ _⟩
  zero_mem := (isDNSpace_zeroSpace U).zero_mem
  add_mem := (isDNSpace_zeroSpace U).add_mem
  smul_mem := (isDNSpace_zeroSpace U).smul_mem

theorem ground_dual (U : Set ℂ) (μ : Measure ℂ) :
    dualNormSq U (zeroSpace U) μ = dualNormSq univ (zeroSpace U) μ :=
  dualNormSq_congr_energy fun _ hf =>
    (energy_eq_of_tsupport_subset hf.2.2).trans
      (energy_eq_of_tsupport_subset (subset_univ _)).symm

theorem ground_cov {U : Set ℂ} {μ ν : Measure ℂ}
    (hμ : IsAdmissibleDual univ (zeroSpace U) μ)
    (hν : IsAdmissibleDual univ (zeroSpace U) ν) :
    dualCov U (zeroSpace U) μ ν =
      ⟪rieszVec univ (zeroSpace U) μ, rieszVec univ (zeroSpace U) ν⟫ := by
  rw [← dualCov_eq_inner_rieszVec (ground_space U) hμ hν]
  unfold dualCov
  simp only [ground_dual U]

theorem ground_mono {V U : Set ℂ} (h : V ⊆ U) :
    gradClosure univ (zeroSpace V) ≤ gradClosure univ (zeroSpace U) :=
  Submodule.topologicalClosure_mono (Submodule.span_mono
    (image_mono fun _ hf => ⟨hf.1,hf.2.1,hf.2.2.trans h⟩))

theorem ground_bound {V U : Set ℂ} (h : V ⊆ U) {μ : Measure ℂ}
    (hμ : IsAdmissibleDual univ (zeroSpace U) μ) :
    IsAdmissibleDual univ (zeroSpace V) μ :=
  ⟨hμ.1,hμ.2.1,lt_of_le_of_lt (dualNormSq_mono_space (V := zeroSpace V) (V' := zeroSpace U)
    (fun _ hf => ⟨hf.1,hf.2.1,hf.2.2.trans h⟩)) hμ.2.2⟩

theorem ground_dense {V : Set ℂ} {x : GradSpace univ} (hx : x ∈ gradClosure univ (zeroSpace V)) :
    x ∈ closure (gradFeat univ '' zeroSpace V) := by
  change x ∈ (gradClosure univ (zeroSpace V) : Set (GradSpace univ)) at hx
  rw [gradClosure,Submodule.topologicalClosure_coe] at hx
  exact closure_mono (fun _ hw => mem_image_of_mem_span (ground_space V) hw) hx

end IGBlueprint.Lib.N24_4
