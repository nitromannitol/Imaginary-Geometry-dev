import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_1_AllowedChart

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem MapSimple {k : ℝ} {s : Side} {u : Wall} {h : HField} {c : Cursor}
    (hc : CursorGeom k s u h c) (hl : c.done = false)
    {A : Curve} (ha : A.Simple) (h0 : A.start = pt 0) (hr : A.trace ⊆ Allowed8 s) :
    let B := A.map c.chart
    B.Simple ∧ c.past.finish = B.start ∧ c.past.trace ∩ B.trace = {c.past.finish} ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∃ z ∈ A.openTrace, B.run t = c.chart z := by
  intro B
  obtain ⟨hcont, hinj, -, havoid⟩ := AllowedChart hc hl
  have hK : IsCompact A.trace := isCompact_Icc.image (N17_2Window.continuous_run A)
  have hsub : A.trace ⊆ closure half := fun z hz => (hr hz).1
  have hf : ContinuousOn c.chart A.trace := hcont.mono hsub
  have hBs : B.Simple := curve_simple_map ha hK hf Subset.rfl (hinj.mono hr)
  have hBstart : B.start = c.chart (pt 0) := by
    rw [← h0]; exact curve_start_map hK hf Subset.rfl
  have hBfin : B.finish = c.chart A.finish := curve_finish_map hK hf Subset.rfl
  have hBtr : B.trace = c.chart '' A.trace := curve_trace_map hK hf Subset.rfl
  have hfin : c.past.finish = c.chart (pt 0) := by simpa [hl] using hc.finish_eq
  have hjoin : c.past.finish = B.start := hfin.trans hBstart.symm
  refine ⟨hBs, hjoin, ?_, ?_⟩
  · ext z; constructor
    · rintro ⟨h1, h2⟩
      rw [hBtr] at h2
      obtain ⟨w, hw, rfl⟩ := h2
      rw [mem_singleton_iff, hfin, havoid w (hr hw) h1]
    · rintro rfl
      exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, hjoin.symm⟩⟩
  · intro t ht
    have htm : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
    have hmem : B.run t ∈ B.trace := ⟨t, htm, rfl⟩
    rw [hBtr] at hmem
    obtain ⟨z, ⟨r, hrI, rfl⟩, hz⟩ := hmem
    refine ⟨A.run r, ⟨r, ⟨lt_of_le_of_ne hrI.1 ?_, lt_of_le_of_ne hrI.2 ?_⟩, rfl⟩, hz.symm⟩
    · rintro rfl
      have h1 : B.run t = B.run 0 := by
        rw [← hz]; exact (congrArg c.chart h0).trans hBstart.symm
      exact ht.1.ne' (hBs htm unitInterval.zero_mem h1)
    · rintro rfl
      have h1 : B.run t = B.run 1 := by rw [← hz]; exact hBfin.symm
      exact ht.2.ne (hBs htm unitInterval.one_mem h1)

end IGBlueprint.Lib.N8_1StageAlign
