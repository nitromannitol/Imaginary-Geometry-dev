import IGBlueprint.Lib.N28_1CloseGap
import IGBlueprint.Lib.N28_1RetainedPlane
import IGBlueprint.Lib.N28_1NextPhysical

/-! The complete actual local rule at any finite closing record stop.
Every premise is supplied by the actual stationary plane ray law.
The expanded statements are definitionally the frozen S28Loops
predicates, without importing the numbered root. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N28_1IntervalRule
open N28_1NextPhysical N28_1RetainedPlane N28_1RadialBankEvent N28_1CloseGap
open N28_1ClosedAccess N28_1BankOutcome N28_1BankState N28_1TipCode

def RetainedAt (a : PlaneRay) (s t : ℝ) :=
  let r := a.inward s
  let d := (t-s).toNNReal
  let e : Side := if a.X s=0 then .left else .right
  let C := {u∈Ioc 0 d | r.tip u∈circle}
  ∃ ε∈Ioo (0:ℝ) fullTurn,
    (∀ x∈Ioo 0 ε,let z := cis (a.w s-e.sign*x);
      z∈closure (r.dom d) ∧ z∉r.trace d) ∧
    ∃ x : ℝ≥0→ℝ,StrictMonoOn x C ∧
      ∀ u∈C,x u∈Ioo 0 (fullTurn-ε) ∧ r.tip u=cis (a.w s+e.sign*x u)

def RuleAt (a : PlaneRay) (s : ℝ) :=
  (a.X s=0∨a.X s=fullTurn) ∧
  (∀ t>s,¬(∃ u∈Ico s t,a.η u=a.η t)→InjOn a.η (Icc s t)→RetainedAt a s t) ∧
  ((∃ t,∃ u∈Ico s t,a.η u=a.η t)→∃ t,NextAt a s t)

/-- All local-rule clauses hold simultaneously at any finite actual
record stop on the event that the time is a physical loop closure. -/
theorem ae_interval_rule {p : Seed} (hp : p.good) (hk : p.q<4)
    {τ : PlaneRay→ℝ} (hτ : RecordStop p.rayLaw PlaneRay.past τ) :
    ∀ᵐ a∂p.rayLaw,(∃ u,ClosesAt a u (τ a))→RuleAt a (τ a) := by
  filter_upwards [(N21_3.rayLaw_planeLaw p hp).2.1,N23_1.ae_simple_logLift_rayLaw hp hk,
    ae_closing_gap hp hk,ae_inward_event hp hk hτ] with a ha ⟨l,hl,hli,hexp⟩ hClose hE
  intro hClosed
  obtain ⟨u,hOld⟩ := hClosed
  let s := τ a
  let r := a.inward s
  obtain ⟨hus,he,hI,hzero,hpole,hdom⟩ := hOld
  have hU := N24_5.continuous_U_of_generated ha.1
  have hgap := hClose u s hus he
  obtain ⟨hW,hc,hgen⟩ := inward_data ha.1 hU s
  have hCode := tipCode_eq hW hc hgen
  have hW0 : r.W 0=a.w s := by simp [r,PlaneRay.inward]
  have hno : ∀ t>0,r.tip t≠cis (a.w s) := by
    intro t ht
    simpa [hCode,hW0] using hE.1 t ht
  have hphys := no_physical_return ha.1 hus he hI hdom hno
  refine ⟨hgap,?_,next_of_repeat ha.1 hl hli hexp ⟨hus,he,hI,hzero,hpole,hdom⟩ hphys⟩
  intro t ht _ hSimple
  have h := retained_at_simple ha.1 hU hl hli hexp ht hSimple hgap hE
  simpa [RetainedAt,BankOutcome,fullTurn,hW0,hits,Radial.trace,Radial.dom,Radial.tip] using h

end IGBlueprint.Lib.N28_1IntervalRule

#print axioms IGBlueprint.Lib.N28_1IntervalRule.RetainedAt
#print axioms IGBlueprint.Lib.N28_1IntervalRule.RuleAt
#print axioms IGBlueprint.Lib.N28_1IntervalRule.ae_interval_rule
