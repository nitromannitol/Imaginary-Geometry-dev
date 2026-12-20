import IGBlueprint.Lib.N22_1ProperAmbientPlane
import IGBlueprint.Lib.N22_1AmbientCollarEquiv

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2

/-- Restriction of the plane zero extension, shifted by the prescribed
harmonic mean, realizes exactly the proper Dirichlet law. -/
theorem exists_proper_baseline_plane_model {U : Window} (hU : ZBAdmissible U)
    {m : ℂ→ℝ} (hm : Harmonic (points U) m) :
    ∃ ν : Measure PlaneField,IsProbabilityMeasure ν ∧ IsZBGFFExtOn U ⊤ id ν ∧
      gffLaw U m=ν.map (fun T=>restrictDist U T+regular U m) := by
  have hml : LocallyIntegrableOn m (points U) volume := (continuousOn_of_harmonic hm).locallyIntegrableOn U.isOpen.measurableSet
  have hRep : Represents (regular U m) (points U) m := fun φ _=>regular_apply hml φ
  obtain ⟨ξ,hξ,hξZ,hξChar⟩ := exists_ambient_zb_law hU (le_rfl : U≤U)
  letI := hξ
  have he := ambient_restrict_gffLaw (le_rfl : U≤U) hU hξZ hm hRep
  have hId (T : Fld U) : restrictDist U T=T := by
    apply fld_ext
    intro φ
    rw [restrictDist_apply]
    congr 1
    ext z
    rw [coe_testIncl le_rfl]
  rw [show (fun T : Fld U=>restrictDist U (id T+regular U m))=fun T=>T+regular U m from funext fun T=>hId _] at he
  have hQ (c : CoordJ) : (∫ T,cis (T (comb U c))∂gffLaw U m)=
      charGaussian (regular U m (comb U c)) (greenCov (points U) (comb U c) (comb U c)) := by
    rw [←he]
    exact ambient_shift_char hξChar (regular U m) _
  letI := isProbabilityMeasure_gffLaw hU hml
  exact proper_ambient_law_as_plane hU (regular U m) hQ

end IGBlueprint.Lib.N22_1
