import IGBlueprint.Lib.N27_4_GateActual
import IGBlueprint.Lib.N27_4_JointCongr
import IGBlueprint.Lib.N27_4_JointGeom
import IGBlueprint.Lib.N27_4_JointVisible
import IGBlueprint.Lib.N27_4_NoReturn
import IGBlueprint.Lib.N27_4_RefCutData
import IGBlueprint.Lib.N27_4_RefSupply
import IGBlueprint.Lib.N27_4_SlotDefs

/-! The slot readings of a gate (Node 27.4, card 207). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem RefCut.supply {k : ℝ} {e : Side} {g : GatePair} (z : RefCut k e g)
    (hk : flowing k) (hg : g.ordered k e) {G : Set HField} {L R : HField → Curve}
    (hc : z.Carrier G L R) {δ : ℝ} (hδ : 0 < δ) {p : CorridorNestSpec g δ}
    (b : z.Tests G L R p) :
    ClearInputs k e g p (gateSlots k p b.X b.Y) z.u z.v (b.E ∩ b.D) z.f z.angle z.lo z.hi ∧
    ∀ K : ℕ → Set ℂ, (∀ n, IsClosed (K n)) →
      NoReturn k e g z.u z.v (b.E ∩ b.D) z.f K := by
  have hE : MeasurableSet (b.E ∩ b.D) := b.ex.1.inter b.ey.1
  have hin : ∀ h ∈ b.E ∩ b.D, InnerStage (z.A h) ∧ InnerStage (z.B h) ∧
      ActiveCapSep (z.A h) (z.B h) z.u z.v ∧ z.lo h < z.hi h := fun h hh => by
    obtain ⟨g1, g2, g3, g4, -⟩ := hc.good h (b.ex.2.1 hh.1)
    exact ⟨g1, g2, g3, g4⟩
  have hgeom : RefGeom k e g z.u z.v (b.E ∩ b.D) z.f z.angle z.lo z.hi :=
    joint_geom hk hg z.u z.v hE hin
  obtain ⟨hf, -, -, hT⟩ := joint_visible p hc.measA hc.measB hE (fun h hh => (hin h hh).1)
    (fun h hh => (hin h hh).2.1) (ordered_select hg) z.s z.t (fun h hh => (hin h hh).2.2.2)
  refine ⟨⟨z.hu, z.hv, hE, b.psi, hT, hf, hgeom, z.actual hg hc hδ b⟩, fun K hK => ?_⟩
  refine no_return_of_tracks hk hg hE hgeom hf ?_ K hK
  intro x hx y hy h1 h2 w _
  exact congrFun (joint_congr (hin x hx).1 (hin x hx).2.1 (hin y hy).1 (hin y hy).2.1 z.hu z.hv
    (e.select g.y g.x) (e.select g.x g.y) h1 h2).2.2.2.1 w

end IGBlueprint.Lib.N27_4
