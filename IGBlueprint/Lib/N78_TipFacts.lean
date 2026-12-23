import IGBlueprint.S78AnnulusData
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N77_5RayOuter

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open IGBlueprint.Lib.N77_5RayMeas

namespace IGBlueprint.Lib.N78_TipFacts

/-- At its capacity time the curve is at the tip. -/
theorem run_capTime {A : Curve} (hg : stubGeometry A) (s : ℝ) :
    A.run ((coordinateRay A).capTime A s) = pt ((coordinateRay A).η s) := by
  have hgen : (coordinateRay A).generated := hg.2.1
  have hc := IGBlueprint.Lib.N17_2Window.continuous_run A
  have hmem : (coordinateRay A).capTime A s ∈
      closure {t ∈ unitInterval | A.part 0 t = (coordinateRay A).prefixTo s} :=
    csInf_mem_closure (prefix_nonempty hg s) ⟨0, fun v hv => hv.1.1⟩
  refine closure_minimal (t := {t | A.run t = pt ((coordinateRay A).η s)}) ?_
    (isClosed_eq hc continuous_const) hmem
  intro t ht
  show A.run t = pt ((coordinateRay A).η s)
  rw [← IGBlueprint.Lib.N31_6.finish_part A 0 t, ht.2,
    IGBlueprint.Lib.N27_1.PrefixState.finish_prefixTo hgen]

/-- E1e. What `singleTip` says about the tip of the stub. -/
theorem tip_facts (A : Curve) (hg : stubGeometry A) (s : ℝ) (hst : singleTip A s) :
    let e := coordinateRay A
    e.η s ≠ 0 ∧ e.η s ∉ e.η '' Iio s ∧
      pt (e.η s) ∈ closure (connectedComponentIn (e.prefixTo s).traceᶜ pole) := by
  intro e
  have hmono : StrictMono (e.capTime A) := hg.2.2.2.1
  have htimes : A.times (pt (e.η s)) = {e.capTime A s} := hst
  have hin : ∀ u, e.capTime A u ∈ Ioo (0:ℝ) 1 := capTime_mem hg
  have hmem : ∀ u, e.η u = e.η s → e.capTime A u = e.capTime A s := by
    intro u hu
    have h : e.capTime A u ∈ A.times (pt (e.η s)) :=
      ⟨⟨(hin u).1.le, (hin u).2.le⟩, by rw [← hu]; exact run_capTime hg u⟩
    rw [htimes] at h
    exact h
  refine ⟨fun h0 => ?_, ?_, ?_⟩
  · have hbot : Tendsto (e.capTime A) atBot (𝓝 0) := hg.2.2.2.2.2.1
    have hη : Tendsto e.η atBot (𝓝 0) := (hg.2.1 0).1
    have h1 : Tendsto (fun u => A.run (e.capTime A u)) atBot (𝓝 (A.run 0)) :=
      ((IGBlueprint.Lib.N17_2Window.continuous_run A).tendsto 0).comp hbot
    have h2 : Tendsto (fun u => A.run (e.capTime A u)) atBot (𝓝 (pt 0)) := by
      rw [show (fun u => A.run (e.capTime A u)) = fun u => pt (e.η u) from
        funext (run_capTime hg)]
      exact (OnePoint.continuous_coe.tendsto 0).comp hη
    have hrun : A.run 0 = pt 0 := tendsto_nhds_unique h1 h2
    have h : (0:ℝ) ∈ A.times (pt (e.η s)) := by
      rw [h0]; exact ⟨unitInterval.zero_mem, hrun⟩
    rw [htimes] at h
    have h' : (0:ℝ) = e.capTime A s := h
    exact (hin s).1.ne h'
  · rintro ⟨u, hu, hus⟩
    exact (hmono hu).ne (hmem u hus)
  · have h := hg.2.2.1 s ⟨e.capTime A s, ⟨le_rfl, (hin s).2.le⟩, rfl⟩
    rw [run_capTime hg s] at h
    exact h

#print axioms tip_facts
end IGBlueprint.Lib.N78_TipFacts
