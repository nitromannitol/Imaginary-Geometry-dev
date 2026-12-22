import IGBlueprint.Lib.N27_4_JointCompare
import IGBlueprint.Lib.N27_4_LabelLaunch
import IGBlueprint.Lib.N27_4_LabelTests
import IGBlueprint.Lib.N27_4_RefCutData
import IGBlueprint.Lib.N27_4_RefRegular
import IGBlueprint.Lib.N27_4_SlotMean

/-! Comparison of the reference pair with the gate (Node 27.4, card 214). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem RefCut.compare {k : ℝ} {e : Side} {g : GatePair} (z : RefCut k e g)
    (hk : flowing k) (hg : g.ordered k e) {G : Set HField} {L R : HField → Curve}
    (hc : z.Carrier G L R) {h : HField} {Q : Measure HField}
    (hh : h ∈ G) (hm : z.MeanData h Q)
    (hs : ∀ᵐ y ∂Q, y ∈ G ∧ z.f y = z.f h ∧ z.angle y = z.angle h)
    (hl : LabelLaunch k 0 z.s z.A (z.A h) Q)
    (hr : LabelLaunch k (-(e.sign * g.height k)) z.t z.B (z.B h) Q)
    (hb : SlotBoundary (z.A h) z.s (e.select g.y g.x) (z.f h) (z.angle h))
    (hd : SlotBoundary (z.B h) z.t (e.select g.x g.y) (z.f h) (z.angle h)) :
    z.LabelCase G h Q := by
  obtain ⟨M, N, J, U, hU, hJh, hJl, hMr, hNr, hMe, hNe⟩ := hm
  obtain ⟨c1, c2, c3, c4⟩ := RefCut.centers hg
  obtain ⟨iA, iB, -⟩ := hc.good h hh
  have hv := z.view hg hc hh
  have m1 := slot_mean iA z.times.1 hk.1 hg.1.1 c3 (c := 0)
    (d := e.select (-g.β * chi k) (-(e.sign * g.height k) - g.β * chi k))
    (by linarith [c1]) hMr hMe (K := fillH (jointSet (z.A h) (z.B h) z.s z.t)) hb
  have m2 := slot_mean iB z.times.2 hk.1 hg.1.1 c4 (c := e.sign * g.height k)
    (d := e.select (-g.β * chi k) (-(e.sign * g.height k) - g.β * chi k))
    (by linarith [c2]) hNr hNe (K := fillH (jointSet (z.A h) (z.B h) z.s z.t)) hd
  have hx : GateLimit g k g.x (e.select (-g.β * chi k) (-(e.sign * g.height k) - g.β * chi k))
      (hvalue J) (z.f h) (z.angle h) := by
    cases e
    · exact m2
    · exact m1
  have hy : GateLimit g k g.y (e.select (-g.β * chi k) (-(e.sign * g.height k) - g.β * chi k))
      (hvalue J) (z.f h) (z.angle h) := by
    cases e
    · exact m1
    · exact m2
  obtain ⟨ε, hε, hcomp⟩ := joint_compare hk hg.1 hv hU hJh hJl hx hy
  refine ⟨hh, hs, hl, hr, hb, hd, ε, hε, fun δ hδ p => ?_⟩
  refine hcomp δ hδ p (refVisible k e g p z.f z.angle) (hs.mono fun y hy => ?_)
  change coordField p.obsWin (z.f y) (z.angle y) (chi k) _ = coordField p.obsWin (z.f h) (z.angle h) (chi k) _
  rw [hy.2.1, hy.2.2]

end IGBlueprint.Lib.N27_4
