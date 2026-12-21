import IGBlueprint.Lib.N4_1GeneratedRecordProtection
import IGBlueprint.Lib.N4_1OriginalStageRecord
import IGBlueprint.Lib.N4_1LaunchRecordRead
import IGBlueprint.Lib.N4_1Stage

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex QuantumZipper InteractingSLE IGBlueprint ConformalImage
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

/-- The physical record's measurable generated stage reader also
supplies its exact normalized capacity and whole stopped driver. -/
theorem protected_record_driver_read {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {R : Curve → Stage}
    (hRead : ∀ (a : Stage) (d : Curve), a.generated → Continuous a.W → a.W 0=0 →
      0<a.life → a.life≠⊤ → (∀ t : ℝ≥0, a.life≤t → a.W t=a.W a.life.toNNReal) →
      a.path=launchRecordMap N A d → a.path.trace⊆pt '' launchClosedCap N A →
      (R d).life=a.life ∧ (R d).W=a.W ∧ (R d).η=a.η) :
    ∀ (a : Stage) (s : ℝ≥0), a.generated → Continuous a.W → a.W 0=0 → 0<s →
      (s:ℝ≥0∞)≤a.life → (∀ t<s,pt (a.η t)∉A.embed '' N.inner.edge.trace) →
      ((s:ℝ≥0∞)=a.life ∨ pt (a.η s)∈A.embed '' N.inner.edge.trace) →
      (let d := A.segment N a.path; ((R d).life,(R d).W))=((s:ℝ≥0∞),fun t=>a.W (min s t)) := by
  intro a s hg hW h0 hs hsl hb he
  let b := actualStoppedStage a s
  let d := A.segment N a.path
  obtain ⟨hbg,hbp,hbt,_⟩ := actual_launch_record_stage hN hA hg hW hs hsl hb he
  have hbc : Continuous b.W := hW.comp (continuous_const.min continuous_id)
  have hb0 : b.W 0=0 := by simpa [b] using h0
  have hbfr (t : ℝ≥0) (ht : b.life≤t) : b.W t=b.W b.life.toNNReal := by
    have ht' : s≤t := ENNReal.coe_le_coe.1 ht
    simp [b,min_eq_left ht']
  obtain ⟨hl,hw,_⟩ := hRead b d hbg hbc hb0 (ENNReal.coe_pos.2 hs)
    ENNReal.coe_ne_top hbfr hbp hbt
  exact Prod.ext hl hw

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.protected_record_driver_read
