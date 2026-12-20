import IGBlueprint.Lib.N22_1AbsoluteExitExistence
import IGBlueprint.Lib.N22_1ForwardAbsoluteExit
import IGBlueprint.Lib.N22_1AbsoluteQuotientGraph
import IGBlueprint.Lib.N22_1AbsoluteGraphCollapse
import IGBlueprint.Lib.N22_1MaxGraph

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 N25_2

/-- The genuine proper exit law constructed inside a prescribed
observation window inherits the plane graph on that local quotient. -/
theorem exists_proper_exit_graph (p : Seed) (hp : p.good) {U V O : Window}
    {m : ℂ→ℝ} (hU : properData U m) (hV : exitWindow V U) (hO : exitWindow O U)
    (hVO : insideCompactly V O) (hGraph : PlaneGraph p) :
    ∃ J : Measure (ExitPair U),ExitPrescription p m V J ∧
      Recovers J (fun x=>reduceField p.r (restrictField O x.2)) (fun x=>x.1.exitPath V) := by
  obtain ⟨Ω,mΩ,P,hP,h,hh⟩ := GFFExist.exists_normalizedWPGFF
  letI := mΩ
  letI := hP
  obtain ⟨Q,hQ,F,hF,hJoin,hRed,hS,hField⟩ := exists_absolute_exit_with_source p hp hV hh.1
  letI := hQ
  let S := (ENNReal.ofReal p.r • (Q.prod (Measure.count : Measure ℤ))).map
    (fun x=>((absoluteSampler p F x).1.exitRay V,(absoluteSampler p F x).2))
  have hS' : AbsoluteExitLaw p V S := hS
  have hField' : S.map Prod.snd=(P.prod volume).map (model 1 h) := hField
  have hKne : (closure (points V)).Nonempty := ⟨0,subset_closure hV.1⟩
  obtain ⟨G⟩ := exists_exit_seam_setup hV.2.2.1 hKne hVO.2 (subset_closure.trans hO.2.2.2)
  have hA : (points G.A).Nonempty := G.A_nonempty hKne
  obtain ⟨hFull,hReduce⟩ := absolute_quotient_graph hp hV hA hGraph hF hJoin hRed hS'.1
  have hLocal := absolute_graph_collapse hh hU hV G hS' hFull
  obtain ⟨J,hJ,hGraphJ⟩ := forward_absolute_exit_graph hh hU hV G hS' hField'
  obtain ⟨_,g,hg,hGraphA⟩ := hGraphJ (hReduce hLocal)
  have hOU : O≤U := subset_closure.trans hO.2.2.2
  have hAO : G.A≤O := subset_closure.trans G.AO.2
  have hOne : (points O).Nonempty := ⟨0,hO.1⟩
  obtain ⟨φ,hφ⟩ := N30_2BoundaryHilbertSchmidt.exists_unit_anchor hOne
  let f (x : ModField O p.r) := g (x.part G.A)
  have hf : Measurable f := hg.comp (measurable_mod_part (seed_r_pos hp) hAO hOne)
  refine ⟨J,hJ,((show Measurable (reduceField (U:=O) p.r) from fun _ h=>h).comp
    ((measurable_restrictField hOU).comp measurable_snd)).aemeasurable,f,hf,?_⟩
  filter_upwards [hGraphA] with x hx
  change g ((reduceField p.r (restrictField O x.2)).part G.A)=_
  rw [part_reduce (seed_r_pos hp) hAO hφ]
  rw [restrictField_trans hAO hOU]
  rw [restrictField_eq (hAO.trans hOU)]
  exact hx

end IGBlueprint.Lib.N22_1
