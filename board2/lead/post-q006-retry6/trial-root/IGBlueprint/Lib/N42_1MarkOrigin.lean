import IGBlueprint.Lib.N42_1ConnectorProfile
import IGBlueprint.Lib.N42_1SurvivingRead
import IGBlueprint.Lib.N42_1ClosedChart
import IGBlueprint.Lib.N42_1Angle
import IGBlueprint.Lib.N42_1HeightInvariant

/-! A current force vertex off the accumulated trace is a genuine
original boundary change. This survives both real connectors and
closed flow updates; hence unused connectors spend original vertices. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open Set Topology Complex InteractingSLE QuantumZipper
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1MarkOrigin

open N42_1RayProfile N42_1PhysicalMarks N42_1InverseOrder N42_1ClosedChart

def MarkOrigin (b : Steps) (c : Cursor) : Prop :=
  ∀ x∈c.w.marks, c.chart (realPt x)∉c.past.trace →
    ∃ y∈b.changes,c.chart (realPt x)=realPt y

/-- The zero marks introduced by an ordinary angle turn are already
on the old trace, and all other marks are unchanged. -/
theorem turn_origin {b : Steps} {c : SwitchState} (h : MarkOrigin b c.toCursor) (k θ : ℝ) :
    ∀ x∈(c.turn k θ).marks,c.chart (realPt x)∉c.past.trace →
      ∃ y∈b.changes,c.chart (realPt x)=realPt y := by
  intro x hx
  rw [N42_1HeightInvariant.turn_marks_eq] at hx
  exact h x hx

/-- At a finite connector the only new seed mark lies on the old plus
new trace. Every other label is translated from a previous mark. -/
theorem connector_origin {b : Steps} {c : SwitchState} {d : Cursor} (k θ y : ℝ)
    (h : MarkOrigin b c.toCursor) (hdw : d.w=(c.turn k θ).atNewRoot k y)
    (hchart : d.chart=c.chart∘translate (y:ℂ))
    (htrace : d.past.trace=c.past.trace∪(c.chart∘realPt) '' uIcc 0 y) : MarkOrigin b d := by
  intro x hx hfree
  have hx0 : x≠0 := by
    intro hz
    apply hfree
    rw [hz,hchart,Function.comp_apply,show translate (y:ℂ) (realPt 0)=realPt y by
      change pt (0+(y:ℂ))=pt (y:ℂ);simp,htrace]
    exact Or.inr ⟨y,right_mem_uIcc,rfl⟩
  have hx' : x∈((c.turn k θ).atNewRoot k y).marks := by rwa [←hdw]
  have hmark := connector_mark_physical hx' hx0
  have he : d.chart (realPt x)=c.chart (realPt (y+x)) := by
    rw [hchart,Function.comp_apply]
    change c.chart (pt ((x:ℂ)+(y:ℂ)))=_
    rw [←Complex.ofReal_add,add_comm]
    rfl
  have hfree' : c.chart (realPt (y+x))∉c.past.trace := fun hp=>hfree (by rw [he,htrace];exact Or.inl hp)
  obtain ⟨z,hz,he'⟩ := turn_origin h k θ (y+x) hmark hfree'
  exact ⟨z,hz,he.trans he'⟩

/-- At a closed actual flow stop, a marked coordinate of the new word
that is off the enlarged trace has an old surviving marked preimage. -/
theorem flow_origin {b : Steps} {c : SwitchState} {d : Cursor} {a : Stage} {β : ℝ≥0 → ℝ} {k θ : ℝ}
    (h : MarkOrigin b c.toCursor) (hg : a.generated) (hf : a.toDrive.frozen (c.turn k θ))
    (hp : IsIntegratedSLEPath k (c.turn k θ).xL (c.turn k θ).xR (c.turn k θ).ρL (c.turn k θ).ρR
      a.W (fun i=>a.toDrive.left (c.turn k θ) i) (fun j=>a.toDrive.right (c.turn k θ) j) β a.life)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞)≤a.life)
    (hdw : d.w=a.reword (c.turn k θ) T)
    (hchart : d.chart=c.chart∘a.zipChart T)
    (htrace : d.past.trace=c.past.trace∪(c.chart∘pt) '' a.track T) : MarkOrigin b d := by
  intro x hx hfree
  have hZ := zipChart_closed hg hf.1 hp.1 hT hTl
  have hx0 : x≠0 := by
    intro hz
    apply hfree
    rw [hz,hchart,Function.comp_apply,show realPt 0=pt 0 by rfl,hZ.2.2.2.1,htrace]
    exact Or.inr ⟨a.η T,⟨T,⟨bot_le,le_rfl⟩,rfl⟩,rfl⟩
  obtain ⟨s,hs⟩ := N42_1HeightInvariant.exists_side_ray hx0
  have he : d.chart (realPt x)=c.chart (pt (extendFrom H (a.unzip T) (x:ℂ))) := by
    rw [hchart,Function.comp_apply,hZ.2.2.2.2.2 (N4_5ZE.realPt_mem_cl x)]
    change c.chart (N6_3Inv.uzChart a.toDrive.realDriver T (pt (x:ℂ)))=_
    rw [N4_6Zip.uzChart_coe_of_mem (by simp [Hbar] : (x:ℂ)∈Hbar)]
    try rfl
  have hoff : extendFrom H (a.unzip T) (x:ℂ)∉a.track T := by
    intro htrack;apply hfree;rw [he,htrace];exact Or.inr ⟨_,htrack,rfl⟩
  obtain ⟨y,hy,hyEq,u,hu,hux⟩ := inverse_live hg hf.1 hp.1 hT hTl hs hoff
  have hOld : y∈(c.turn k θ).marks := by
    by_contra hn
    have hnew := (N42_1SurvivingRead.surviving_read hf hp hT hTl hn hu).2.1
    rw [hux,Complex.ofReal_re,←hdw] at hnew
    exact hnew hx
  have he' : d.chart (realPt x)=c.chart (realPt y) := by rw [he,hyEq];rfl
  have hOldFree : c.chart (realPt y)∉c.past.trace := fun h=>hfree (by rw [he',htrace];exact Or.inl h)
  obtain ⟨z,hz,hzy⟩ := turn_origin h k θ y hOld hOldFree
  exact ⟨z,hz,he'.trans hzy⟩

end IGBlueprint.Lib.N42_1MarkOrigin

#print axioms IGBlueprint.Lib.N42_1MarkOrigin.turn_origin
#print axioms IGBlueprint.Lib.N42_1MarkOrigin.connector_origin
#print axioms IGBlueprint.Lib.N42_1MarkOrigin.flow_origin
