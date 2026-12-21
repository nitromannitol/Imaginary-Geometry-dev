import IGBlueprint.Lib.N3_2ZhanLocalTrace
import InteractingSLE.Spec.Sec2.Assembly2Girs
import InteractingSLE.Spec.Supplement.LPTrace

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.Sec2

/-- A consistent family of finite-horizon generating traces determines
the actual all-time trace through the canonical Loewner tip readout. -/
theorem trace_of_unbounded_local_horizons {w : ℝ≥0  →  ℝ} (hw : Continuous w) (hw0 : w 0=0)
    (h : ∀ t : ℝ≥0,∃ T : ℝ≥0∞,(t:ℝ≥0∞)<T ∧ ∃ η,IsGeneratingTrace w T η) :
    IsGeneratingTrace w ⊤ (fun t=>LP.traceAt t w) := by
  let f := fun t : ℝ≥0=>LP.traceAt t w
  have hloc (t : ℝ≥0) : ∃ T : ℝ≥0∞,(t:ℝ≥0∞)<T ∧ ∃ η : ℝ≥0  →  ℂ,
      IsGeneratingTrace w T η ∧ ∀ s : ℝ≥0,(s:ℝ≥0∞)<T  →  f s=η s := by
    obtain ⟨T,ht,η,hη⟩ := h t
    exact ⟨T,ht,η,hη,fun s hs=>LP.traceAt_eq_of_isGeneratingTrace hη hw.continuousOn hw0 hs⟩
  refine ⟨?_,?_,?_⟩
  · obtain ⟨T,hT,η,hη,he⟩ := hloc 0
    exact (he 0 hT).trans hη.1
  · apply Continuous.continuousOn
    apply continuous_iff_continuousAt.2
    intro t
    obtain ⟨T,hT,η,hη,he⟩ := hloc t
    have hn : {s : ℝ≥0 | (s:ℝ≥0∞)<T}∈𝓝 t := (Coupling.isOpen_setOf_coe_lt T).mem_nhds hT
    have hηc : ContinuousAt η t := (hη.2.1 t hT.le).continuousAt
      (mem_of_superset hn fun s hs=>show (s:ℝ≥0∞)≤T from hs.le)
    exact hηc.congr (eventuallyEq_of_mem hn fun s hs=>(he s hs).symm)
  · intro t ht
    obtain ⟨T,hT,η,hη,he⟩ := hloc t
    have heq : f '' Icc 0 t=η '' Icc 0 t := image_congr fun s hs=>he s
      ((ENNReal.coe_le_coe.2 hs.2).trans_lt hT)
    rw [heq]
    exact hη.2.2 t hT

end IGBlueprint.Lib.N3_2
