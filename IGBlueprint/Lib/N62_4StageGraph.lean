import IGBlueprint.S02Field
import IGBlueprint.Lib.N4_1Stage
import IGBlueprint.Lib.N4_1Mk

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N62_4
open IGBlueprint IGBlueprint.Lib ChartExperiment

private def stageFrame : Frame := ⟨hWin,id,id,fun _ => 0⟩

private theorem stageFrame_valid : stageFrame.valid := by
  change Forward (id,id,(fun _ => 0)) H
  refine ⟨⟨QuantumZipper.isOpen_H,InteractingSLE.convex_H.isConnected ⟨Complex.I,by simp [H,QuantumZipper.H]⟩⟩,
    differentiableOn_id,mapsTo_id _,mapsTo_id _,⟨?_,?_⟩,continuousOn_const,?_⟩
  · intro z _
    rfl
  · intro z _
    rfl
  · intro z _
    change ArgOf 0 (deriv (fun x : ℂ => x) z)
    rw [deriv_id'']
    simp [ArgOf,cis]

/-- The stage, including the actual capacity driver and force reads, is
jointly Borel in the word and field. -/
theorem exists_uniform_stageGraph :
    ∃ G : (ℝ × Word) × HField → Stage, Measurable G ∧
      ∀ k w, 0<k → w.ordered → ∀ᵐ p ∂coupled k w,G ((k,w),p.2)=p.1 := by
  obtain ⟨g,hgm,hg⟩ := n2_3.2.2.2.1
  let par : ℝ × Word → ChartExperiment := fun x => ⟨x.1,x.2,stageFrame⟩
  have hpar : Measurable par := measurable_comap_iff.2 (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  let G : (ℝ × Word) × HField → Stage := fun x=>g (par x.1,x.2)
  have hGm : Measurable G := hgm.comp ((hpar.comp measurable_fst).prodMk measurable_snd)
  refine ⟨G,hGm,?_⟩
  intro k w hk hw
  let p := par (k,w)
  have hp : p.valid := ⟨hk,hw,stageFrame_valid⟩
  have hrec : Recovers p.law Prod.snd Prod.fst :=
    N4_1Stage.recovers_stage_of hk hw (N4_1.coupled_spec hk hw)
  exact hg p hp hrec

def uniformStageGraph : (ℝ × Word) × HField → Stage := exists_uniform_stageGraph.choose

theorem measurable_uniformStageGraph : Measurable uniformStageGraph := exists_uniform_stageGraph.choose_spec.1

theorem uniformStageGraph_spec {k : ℝ} (hk : 0<k) {w : Word} (hw : w.ordered) :
    ∀ᵐ p ∂coupled k w,uniformStageGraph ((k,w),p.2)=p.1 :=
  exists_uniform_stageGraph.choose_spec.2 k w hk hw

/-- The uniform read on the field marginal has the actual full coupled law. -/
theorem uniformStageGraph_law {k : ℝ} (hk : 0<k) {w : Word} (hw : w.ordered) :
    HasLawOn (w.field k) (fun h=>(uniformStageGraph ((k,w),h),h)) (coupled k w) := by
  have hm : Measurable (fun h=>(uniformStageGraph ((k,w),h),h)) :=
    (measurable_uniformStageGraph.comp (measurable_const.prodMk measurable_id)).prodMk measurable_id
  refine ⟨hm.aemeasurable,?_⟩
  rw [←N4_1.coupled_snd' hk hw,Measure.map_map hm measurable_snd]
  trans (coupled k w).map id
  · apply Measure.map_congr
    filter_upwards [uniformStageGraph_spec hk hw] with p hp
    exact Prod.ext hp rfl
  · exact Measure.map_id

end IGBlueprint.Lib.N62_4
