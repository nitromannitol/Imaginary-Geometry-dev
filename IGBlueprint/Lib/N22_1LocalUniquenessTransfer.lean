import IGBlueprint.Lib.N22_1ReverseAbsoluteExit
import IGBlueprint.Lib.N22_1ProperRetainedReconstruct
import IGBlueprint.Lib.N22_1FixedSeamKernels
import IGBlueprint.Lib.N22_1LocalExistence

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N25_2

/-- Uniqueness of the absolute stopped intensity determines the entire
proper prescription, since the retained marginal and the conditional
proper exterior kernel reconstruct the original joint law. -/
theorem proper_exit_unique_of_absolute {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {p : Seed} (hp : p.good) {U V : Window} {m : ℂ→ℝ} (hU : properData U m) (hV : exitWindow V U)
    (hUnique : ∀ S₁ S₂ : Measure (PlaneRay×PlaneField),
      AbsoluteExitLaw p V S₁→AbsoluteExitLaw p V S₂→
      S₁.map Prod.snd=(P.prod volume).map (model 1 h)→
      S₂.map Prod.snd=(P.prod volume).map (model 1 h)→S₁=S₂) :
    ∃! J : Measure (ExitPair U),ExitPrescription p m V J := by
  obtain ⟨J,hJ⟩ := exists_proper_exit p hp hU hV
  refine ⟨J,hJ,?_⟩
  intro J' hJ'
  obtain ⟨G⟩ := exists_exit_seam_setup hV.2.2.1 ⟨0,subset_closure hV.1⟩ hV.2.2.2 (le_rfl : U≤U)
  obtain ⟨S,hS,hField,_,hRet⟩ := reverse_absolute_exit_retained hh hU hV G hJ
  obtain ⟨S',hS',hField',_,hRet'⟩ := reverse_absolute_exit_retained hh hU hV G hJ'
  have he := hUnique S' S hS' hS hField' hField
  rw [he] at hRet'
  have hPair : J'.map (fun z=>(z.1,restrictDist G.A z.2))=J.map (fun z=>(z.1,restrictDist G.A z.2)) :=
    hRet'.symm.trans hRet
  obtain ⟨Lw,hLw,Lp,hLp,hLwG,hLpG⟩ := exists_fixed_seam_kernels hh.1 G hU.1.2 hU.2.2.2.2
  letI := hLw
  letI := hLp
  rw [proper_retained_reconstruct hh hU hV G Lw hLwG Lp hLpG hJ',
    proper_retained_reconstruct hh hU hV G Lw hLwG Lp hLpG hJ,hPair]

end IGBlueprint.Lib.N22_1
