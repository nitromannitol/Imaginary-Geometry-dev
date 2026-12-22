import IGBlueprint.Bands
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N10_2Ext
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N25_1ZeroOnly
import IGBlueprint.Lib.N25_2Dual
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N7_3OnePass

/-! 9.3/22. Geometry, count and stage regularity along one pass. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_3Geometry

theorem CursorFacts {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ} (hk : ordinary k) (s : Side)
    {prior : Ω → X} {F : Ω → Pass}
    (hFk : ∀ ω, (F ω).k = k) (hFs : ∀ ω, (F ω).side = s)
    (hu : ∀ᵐ ω ∂P, (F ω).data.valid) (hf : Pass.fresh P k prior F) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, N7_3Geometry.CursorGeom k s (F ω).data (F ω).field ((F ω).cursor n) ∧
      (((F ω).cursor n).done = false →
        N7_3Base.sepSiteCount s ((F ω).cursor n).w + n ≤ (F ω).data.steps.length) ∧
      (((F ω).cursor n).done = false → ((F ω).cursor n).w.ready →
        let a := sampleStage (k,((F ω).cursor n).w,((F ω).cursor n).h)
        a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.path.Simple ∧
        Disjoint a.path.trace s.opp.physicalRay ∧ (a.life = ⊤ → a.path.finish = pole)) := by
  have hdone : ∀ n, AEMeasurable (fun ω => ((F ω).cursor n).done) P := fun n => by
    have h := hf.2.1
    exact ((measurable_pi_apply n).comp
      (measurable_fst.comp measurable_snd)).snd.snd.fst.comp_aemeasurable h
  have main : ∀ n, ∀ᵐ ω ∂P,
      CursorGeom k s (F ω).data (F ω).field ((F ω).cursor n) ∧
      (((F ω).cursor n).done = false →
        sepSiteCount s ((F ω).cursor n).w + n ≤ (F ω).data.steps.length) := by
    intro n
    induction n with
    | zero =>
      filter_upwards [hu] with ω hω
      have e : (F ω).cursor 0 = Cursor.beginPass k s (F ω).data (F ω).field := by
        show Cursor.beginPass (F ω).k (F ω).side _ _ = _
        rw [hFk, hFs]
      rw [e]
      exact ⟨cursorGeom_beginPass hk s hω _, fun _ => by
        simpa [Cursor.beginPass] using sepSiteCount_passWord_le k s (F ω).data⟩
    | succ n ih =>
      have h := N7_3OnePass.ae_step_geom_and_count hk s F hFk hFs n (hf.1 n)
        (ih.mono fun _ h => h.1) (ih.mono fun _ h => h.2) (hdone n)
      exact h.mono fun ω h => ⟨h.1, h.2.1⟩
  refine ae_all_iff.2 fun n => ?_
  have h := N7_3OnePass.ae_step_geom_and_count hk s F hFk hFs n (hf.1 n)
    ((main n).mono fun _ h => h.1) ((main n).mono fun _ h => h.2) (hdone n)
  filter_upwards [main n, h] with ω h1 h2
  refine ⟨h1.1, h1.2, fun hd hr => ?_⟩
  have h3 := h2.2.2 hd hr
  exact ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2.1⟩

end IGBlueprint.Lib.N9_3
