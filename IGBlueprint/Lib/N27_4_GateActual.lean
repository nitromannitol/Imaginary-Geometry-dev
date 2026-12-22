import IGBlueprint.Lib.N27_4_GateTests
import IGBlueprint.Lib.N27_4_LinkFacts
import IGBlueprint.Lib.N27_4_RefCutData
import IGBlueprint.Lib.N27_4_SlotActual

/-! The actual launches pass the gate tests (Node 27.4, card 206). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem RefCut.actual {k : ℝ} {e : Side} {g : GatePair} (z : RefCut k e g)
    (hg : g.ordered k e) {G : Set HField} {L R : HField → Curve}
    (hc : z.Carrier G L R) {δ : ℝ} (hδ : 0 < δ) {p : CorridorNestSpec g δ}
    (b : z.Tests G L R p) :
    RefGraph k e g p (gateSlots k p b.X b.Y) z.u z.v (b.E ∩ b.D) z.f z.angle := by
  unfold RefGraph
  refine (ae_restrict_iff' (b.ex.1.inter b.ey.1)).2 (Eventually.of_forall fun h hh => ?_)
  obtain ⟨hhE, hhD⟩ := hh
  have hG : h ∈ G := b.ex.2.1 hhE
  obtain ⟨iA, iB, -, -, eL, eR, rA, rB⟩ := hc.good h hG
  have hv := z.view hg hc hG
  obtain ⟨F, hF, hFe, hFx, hFy⟩ := hv.ext
  have fx : p.nx.toNest.outer.flat ⊆ Ioo (-δ) δ := fun u hu => by
    have h5 : -(p.nx.m₃.δ : ℝ) ≤ u ∧ u ≤ (p.nx.m₃.δ : ℝ) := hu
    exact ⟨by linarith [p.hx_col, h5.1], by linarith [p.hx_col, h5.2]⟩
  have fy : p.ny.toNest.outer.flat ⊆ Ioo (-δ) δ := fun u hu => by
    have h5 : -(p.ny.m₃.δ : ℝ) ≤ u ∧ u ≤ (p.ny.m₃.δ : ℝ) := hu
    exact ⟨by linarith [p.hy_col, h5.1], by linarith [p.hy_col, h5.2]⟩
  have ex := b.ex
  have ey := b.ey
  cases e
  · have h1 := slot_actual (A := z.B) (s := z.t) (f := z.f) p.nx.toNest_valid hδ fx z.times.2 ex hhE
      iB (link_hull iB _) hv.diff hv.inj hv.lift hv.right hF hFe hFy rB eR
    have h2 := slot_actual (A := z.A) (s := z.s) (f := z.f) p.ny.toNest_valid hδ fy z.times.1 ey hhD
      iA (link_hull iA _) hv.diff hv.inj hv.lift hv.left hF hFe hFx rA eL
    exact ⟨F, hF, hFe, hFy, hFx, h1.1, h2.1, congrArg (fun c : Curve => c.map (translate g.x)) h1.2,
      congrArg (fun c : Curve => c.map (translate g.y)) h2.2⟩
  · have h1 := slot_actual (A := z.A) (s := z.s) (f := z.f) p.nx.toNest_valid hδ fx z.times.1 ex hhE
      iA (link_hull iA _) hv.diff hv.inj hv.lift hv.left hF hFe hFx rA eL
    have h2 := slot_actual (A := z.B) (s := z.t) (f := z.f) p.ny.toNest_valid hδ fy z.times.2 ey hhD
      iB (link_hull iB _) hv.diff hv.inj hv.lift hv.right hF hFe hFy rB eR
    exact ⟨F, hF, hFe, hFx, hFy, h1.1, h2.1, congrArg (fun c : Curve => c.map (translate g.x)) h1.2,
      congrArg (fun c : Curve => c.map (translate g.y)) h2.2⟩

end IGBlueprint.Lib.N27_4
