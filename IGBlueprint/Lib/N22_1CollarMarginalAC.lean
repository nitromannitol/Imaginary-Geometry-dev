import IGBlueprint.Lib.N22_1SeamLawReferences

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Equivalence of two retained pair laws transfers absolute
continuity to their common exterior collar before restriction. -/
theorem collar_marginal_ac_of_pair {U A X Y : Window}
    (hAU : A≤U) (hYA : Y≤A)
    {P Q : Measure (Fld U)}
    (h : ((Q.map (restrictDist A)).map (fun T=>(restrictDist X T,restrictDist Y T)))≪
      ((P.map (restrictDist A)).map (fun T=>(restrictDist X T,restrictDist Y T)))) :
    Q.map (restrictDist Y)≪P.map (restrictDist Y) := by
  let H := fun T : Fld A=>(restrictDist X T,restrictDist Y T)
  have hHm : Measurable H := (measurable_restrictDist X).prodMk (measurable_restrictDist Y)
  have he (M : Measure (Fld U)) : (((M.map (restrictDist A)).map H).map Prod.snd)=M.map (restrictDist Y) := by
    rw [Measure.map_map measurable_snd hHm]
    change (M.map (restrictDist A)).map (restrictDist Y)=_
    rw [Measure.map_map (measurable_restrictDist Y) (measurable_restrictDist A),
      show (restrictDist Y : Fld A→Fld Y)∘(restrictDist A : Fld U→Fld A)=restrictDist Y from
        funext (InteractingSLE.GFF.restrictDist_restrictDist hYA hAU)]
  have hh := h.map measurable_snd
  change (((Q.map (restrictDist A)).map H).map Prod.snd)≪(((P.map (restrictDist A)).map H).map Prod.snd) at hh
  rwa [he,he] at hh

end IGBlueprint.Lib.N22_1
