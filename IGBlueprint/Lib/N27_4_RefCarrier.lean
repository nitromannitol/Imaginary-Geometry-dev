import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N27_4_RefComparison
import IGBlueprint.Lib.N27_4_RefRegular
import IGBlueprint.Lib.N27_4_LabelTests
import IGBlueprint.Lib.N27_4_RefPositive
import IGBlueprint.Lib.N27_4_JointBoundary
import IGBlueprint.Lib.N27_4_JointCongr
import IGBlueprint.Lib.N27_4_JointScale
import IGBlueprint.Lib.N27_4_PastedPaths
import IGBlueprint.Lib.N27_4_RefCut
import IGBlueprint.Lib.N27_4_RefCutData

/-! The carrier of the reference cut (Node 27.4, card 215). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

attribute [local instance] N7_1F.isProb_word

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem RefCut.carrier {k : ℝ} {e : Side} {g : GatePair} (z : RefCut k e g)
    (hk : flowing k) (hg : g.ordered k e) :
    let P := (refWordL k (e.sign * g.height k)).field k
    ∃ (r : HField → (Window × Window) × HField) (L R : HField → Curve) (G : Set HField),
      Measurable r ∧ z.Carrier G L R ∧
      ∀ᵐ h ∂P, h ∈ z.positive → z.LabelCase G h (condDistrib id r P (r h)) := by
  intro P
  obtain ⟨r, L, R, B, hr, hL, hR, hB, hAm, hBm, hgood, hreg⟩ := z.regular hk hg
  let G : Set HField := {h | h ∈ B ∧ ActiveCapSep (z.A h) (z.B h) z.u z.v ∧ z.lo h < z.hi h}
  have hG : MeasurableSet G := measurable_joint_event hAm hBm hB (fun x hx => (hgood x hx).1)
    (fun x hx => (hgood x hx).2.1) z.u z.v
  have hc : z.Carrier G L R := ⟨hG, hAm, hBm, hL, hR, fun h hh => by
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hgood h hh.1
    exact ⟨g1, g2, hh.2.1, hh.2.2, g3, g4, g5, g6⟩⟩
  refine ⟨r, L, R, G, hr, hc, ?_⟩
  filter_upwards [hreg, pasted_paths hk hg.2.2] with h hh hpq hpos
  obtain ⟨hhB, hQB, hlA, hlB, hm⟩ := hh
  obtain ⟨iA, iB, -⟩ := hgood h hhB
  have hsep : ActiveCapSep (z.A h) (z.B h) z.u z.v := hpos.1
  obtain ⟨hlt, hbA, hbB⟩ := joint_boundary iA iB hsep (ordered_select hg) hpq.1 hpq.2 hpos.2
  have hhG : h ∈ G := ⟨hhB, hsep, hlt⟩
  refine z.compare hk hg hc hhG (hm hpos) ?_ hlA hlB hbA hbB
  filter_upwards [hQB, hlA.1, hlB.1] with y hyB hya hyb
  obtain ⟨jA, jB, -⟩ := hgood y hyB
  obtain ⟨q1, q2, q3, q4, q5⟩ := joint_congr jA jB iA iB z.hu z.hv
    (e.select g.y g.x) (e.select g.x g.y) hya.2.1 hyb.2.1
  exact ⟨⟨hyB, q1.2 hsep, lt_of_eq_of_lt q2 (lt_of_lt_of_eq hlt q3.symm)⟩, q4, q5⟩

end IGBlueprint.Lib.N27_4
