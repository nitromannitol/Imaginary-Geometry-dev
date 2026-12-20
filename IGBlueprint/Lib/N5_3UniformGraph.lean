import IGBlueprint.S02Field
import IGBlueprint.Lib.N4_1Stage
import IGBlueprint.Lib.N4_1Mk

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N5_3
open IGBlueprint IGBlueprint.Lib ChartExperiment

private def identityFrame : Frame := ⟨hWin,id,id,fun _ => 0⟩

private theorem identityFrame_valid : identityFrame.valid := by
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

/-- A jointly Borel graph choice for all ordinary (indeed all positive)
parameters, obtained from the uniform graph theorem of node 2.3. -/
theorem exists_uniform_pathGraph :
    ∃ G : (ℝ × Word) × HField → Curve, Measurable G ∧
      ∀ k w, 0 < k → w.ordered → FieldGraph k w (fun H => G ((k,w),H)) := by
  obtain ⟨g,hgm,hg⟩ := n2_3.2.2.2.1
  let par : ℝ × Word → ChartExperiment := fun x => ⟨x.1,x.2,identityFrame⟩
  have hpar : Measurable par := measurable_comap_iff.2 (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  let G : (ℝ × Word) × HField → Curve := fun x => Curve.ofRaw (PathMeasurable.raw (g (par x.1,x.2)))
  have hGm : Measurable G := PathMeasurable.measurable_path'.comp
    (hgm.comp ((hpar.comp measurable_fst).prodMk measurable_snd))
  refine ⟨G,hGm,?_⟩
  intro k w hk hw
  let p := par (k,w)
  have hp : p.valid := ⟨hk,hw,identityFrame_valid⟩
  have hrec : Recovers p.law Prod.snd Prod.fst :=
    N4_1Stage.recovers_stage_of hk hw (N4_1.coupled_spec hk hw)
  have h := hg p hp hrec
  have hm : Measurable (fun H : HField => G ((k,w),H)) :=
    hGm.comp (measurable_const.prodMk measurable_id)
  refine ⟨hm,?_⟩
  unfold paired
  refine (ae_map_iff (N4_1.aemeasurable_pathPair hk hw)
    (measurableSet_eq_fun (hm.comp measurable_snd) measurable_fst)).2 ?_
  filter_upwards [h,N4_1.ae_good2 hk hw] with a ha hgood
  change Curve.ofRaw (PathMeasurable.raw (g (p,a.2))) = a.1.path
  rw [ha,PathMeasurable.path_eq_raw hgood.1]

def uniformGraph : (ℝ × Word) × HField → Curve := exists_uniform_pathGraph.choose

theorem measurable_uniformGraph : Measurable uniformGraph := exists_uniform_pathGraph.choose_spec.1

theorem uniformGraph_spec {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    FieldGraph k w (fun H => uniformGraph ((k,w),H)) :=
  exists_uniform_pathGraph.choose_spec.2 k w hk hw

theorem uniformGraph_ae_eq {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∀ᵐ H ∂w.field k, uniformGraph ((k,w),H) = graphPath k w H := by
  have h1 := uniformGraph_spec hk hw
  have h2 : FieldGraph k w (graphPath k w) := Classical.epsilon_spec (N4_1Stage.exists_fieldGraph hk hw)
  rw [←N4_1.paired_snd' hk hw]
  refine (ae_map_iff measurable_snd.aemeasurable (measurableSet_eq_fun h1.1 h2.1)).2 ?_
  filter_upwards [h1.2,h2.2] with p h h'
  exact h.trans h'.symm

end IGBlueprint.Lib.N5_3
