import IGBlueprint.Lib.N62_4FarTest
import IGBlueprint.Lib.N62_4ProbeEvent
import IGBlueprint.Lib.N4_1StopFacts
import IGBlueprint.Lib.N61_1F

set_option autoImplicit false
noncomputable section
open Set Topology
open scoped ENNReal
namespace IGBlueprint.Lib.N62_4
open N42_1RecordOperations

/-- The genuine centered probe underlying the far physical test is an
infinite-life generated stage, with its actual full translated path. -/
theorem far_test_stage {k : ℝ} {E : Set (Word × (Curve × HField))} {j : ℕ}
    {w : Word} {x : ℝ} {c : Curve} {h : HField} (ht : FarProbeTest k E j w x c h) :
    let a := probeStage k w x h
    a.generated ∧ a.life=⊤ ∧ a.path.Simple ∧
      physicalProbe k w x h=a.path.map (translate x) := by
  let a := probeStage k w x h
  let d := physicalProbe k w x h
  obtain ⟨hs,hfin,hfar,hmerg,hR,hE,hGraph,hF⟩ := ht
  have hg := N4_6Gen.generated_of_mem hR.1
  have he : a.path=probeGraph k w x h :=
    (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hg)).trans hGraph
  have hmap : d=a.path.map (translate x) := by
    change mapCurve (translateCode x) (probeGraph k w x h)=_
    rw [←he]
    exact mapCurve_eq (N5_2.continuous_translate _).continuousOn (fun _=>rfl) (N4_1.trace_path_subset hg)
  have hf : a.path.finish=pole := by
    apply N5_2L.translate_eq_pole (a:=(x:ℂ))
    rw [←(N59_2.map_endpoints (N5_2.continuous_translate _).continuousOn).2,←hmap]
    exact hfin
  have htop : a.life=⊤ := by
    by_contra hn
    rw [finish_eq_endpoint hg,Stage.endPoint,if_neg hn] at hf
    exact OnePoint.coe_ne_infty _ hf
  have hundo : d.map (translate (-(x:ℂ)))=a.path := by
    rw [hmap,N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _)
      (N5_2.continuous_translate _).continuousOn (mapsTo_univ _ _) (N5_2.continuous_translate _).continuousOn]
    have hid : translate (-(x:ℂ)) ∘ translate (x:ℂ)=id := by
      funext z
      induction z using OnePoint.rec with
      | infty => rfl
      | coe z =>
        change pt (z+(x:ℂ)+ -(x:ℂ))=pt z
        rw [add_neg_cancel_right]
    rw [hid,N61_1.map_id_curve]
  have hsa := N59_2.map_simple hs (N5_2.continuous_translate (-(x:ℂ))) (N5_2L.translate_injective _)
  rw [hundo] at hsa
  exact ⟨hg,htop,hsa,hmap⟩

end IGBlueprint.Lib.N62_4
