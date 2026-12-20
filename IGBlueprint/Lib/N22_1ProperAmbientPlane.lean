import IGBlueprint.Lib.N22_1PlaneAmbientLaw
import IGBlueprint.Lib.N22_1AmbientGaussian

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_2 N25_2 LQGMetric InteractingSLE.GFF

/-- A proper complementary Gaussian law is the restriction of the
intrinsic plane zero extension of that same surviving domain, plus its
entire proper distributional mean. This allows one common energy
regression proof for the plane and proper killed fields. -/
theorem proper_ambient_law_as_plane {U V : Window} (hV : ZBAdmissible V)
    {K : Measure (Fld U)} [IsProbabilityMeasure K] (M : Fld U)
    (hK : ∀ c : CoordJ,(∫ T,cis (T (comb U c))∂K)=
      charGaussian (M (comb U c)) (greenCov (points V) (comb U c) (comb U c))) :
    ∃ ν : Measure PlaneField,IsProbabilityMeasure ν ∧ IsZBGFFExtOn V ⊤ id ν ∧
      K=ν.map (fun T=>restrictDist U T+M) := by
  obtain ⟨ν,hν,hZ,hChar⟩ := exists_plane_ambient_zb_law hV
  letI := hν
  have hF : Measurable (fun T : PlaneField=>restrictDist U T+M) :=
    (measurable_add_fld M).comp (measurable_restrictDist U)
  haveI : IsProbabilityMeasure (ν.map (fun T=>restrictDist U T+M)) := inferInstance
  refine ⟨ν,hν,hZ,?_⟩
  apply fld_measure_eq_of_comb_char
  intro c
  let φ := comb U c
  let ψ := testIncl U ⊤ φ
  rw [hK c]
  change charGaussian (M φ) (greenCov (points V) φ φ)=∫ T : Fld U,cis (T φ)∂ν.map (fun T=>restrictDist U T+M)
  rw [integral_map hF.aemeasurable (show AEStronglyMeasurable (fun T : Fld U=>cis (T φ)) _ from
    (continuous_cis.measurable.comp (measurable_distOn_apply φ)).aestronglyMeasurable)]
  change charGaussian (M φ) (greenCov (points V) φ φ)=
    ∫ T,cis (T ψ+M φ)∂ν
  simp_rw [cis_add]
  rw [integral_mul_const,hChar ψ,show (ψ:ℂ→ℝ)=φ from coe_testIncl le_top φ]
  unfold charGaussian cis
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

end IGBlueprint.Lib.N22_1
