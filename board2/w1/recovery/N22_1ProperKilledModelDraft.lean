import IGBlueprint.Lib.N22_1ProperAmbientPlane
import IGBlueprint.Lib.N22_1AmbientCollarEquiv

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2

/-- The chosen proper killed Gaussian law has an intrinsic proper
zero extension and a common ambient-plane realization. -/
theorem exists_proper_killed_model {U D : Window} (hU : ZBAdmissible U) (hDU : D≤U)
    (M : Fld U) :
    ∃ Q : Measure (Fld U),IsProbabilityMeasure Q ∧
      (∀ φ : Test U,(∫ T,cis (T φ)∂Q)=charGaussian (M φ) (greenCov (points D) φ φ)) ∧
      (∃ ν : Measure (Fld U),IsProbabilityMeasure ν ∧ IsZBGFFExtOn D U id ν ∧
        Q=ν.map (fun T=>T+M)) ∧
      ∃ ξ : Measure PlaneField,IsProbabilityMeasure ξ ∧ IsZBGFFExtOn D ⊤ id ξ ∧
        Q=ξ.map (fun T=>restrictDist U T+M) := by
  obtain ⟨ν,hν,hZ,hChar⟩ := exists_ambient_zb_law hU hDU
  letI := hν
  let Q := ν.map (fun T=>T+M)
  haveI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff (measurable_add_fld M).aemeasurable).2 hν
  have hQ (φ : Test U) : (∫ T,cis (T φ)∂Q)=charGaussian (M φ) (greenCov (points D) φ φ) :=
    ambient_shift_char hChar M φ
  refine ⟨Q,inferInstance,hQ,⟨ν,hν,hZ,rfl⟩,?_⟩
  exact proper_ambient_law_as_plane (zbAdmissible_mono hDU hU) M (fun c=>hQ _)

end IGBlueprint.Lib.N22_1
