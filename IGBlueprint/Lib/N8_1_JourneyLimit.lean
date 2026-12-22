import IGBlueprint.Lib.N8_1_TerminalTest
import IGBlueprint.Lib.N8_1_JourneySub
import IGBlueprint.Lib.N8_1_EndRay
import IGBlueprint.Lib.N8_1_ContinueLine
import IGBlueprint.Lib.N8_1_EndTop
import IGBlueprint.Lib.N8_1_ContinueFire
import IGBlueprint.Lib.N8_1_DownMeas
import IGBlueprint.Lib.N8_1_LiftFire
import IGBlueprint.Lib.N8_1_LiftWalk
import IGBlueprint.Lib.N8_1_FireRealized

/-! 8.1/122: pass values converge along a journey -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem JourneyLimit {k : ℝ} {s : Side} {u : Wall} {v : ℕ → Wall} {p : CodedCursor} {q : ℕ → CodedCursor}
    (h : Journey8 k s u v p q) (hk : ordinary k) (N : ℕ) (hN : sepSiteCount s p.2.1 < N)
    {φ : Curve → ℝ} (hc : Continuous φ) {M : ℝ} (hm : 0 ≤ M) (hb : ∀ C, |φ C| ≤ M) :
    Tendsto (fun n => passValue k s N (downTest8 k s (v n) φ) (q n)) atTop
      (𝓝 (passValue k s N (downTest8 k s u φ) p)) := by
  have hT : ∀ w : Wall, Measurable (downTest8 k s w φ) := fun w =>
    (DownMeas hk s w hc hm hb).2.2.1
  have hB : ∀ (w : Wall) x, |downTest8 k s w φ x| ≤ M := fun w =>
    (DownMeas hk s w hc hm hb).2.2.2
  induction N generalizing v p q with
  | zero => omega
  | succ N IH =>
    by_cases hr : p.2.1.ready
    · obtain ⟨hready, -, -⟩ := pass_cases (k:=k) h.travel.good h.travel.goods h.travel.moving
      have hqr : ∀ n, (q n).2.1.ready := fun n => (hready n).2 hr
      refine LiftFire hk h.travel hr N (hT u) (fun n => hT (v n)) hm (hB u) (fun n => hB (v n))
        (P := fun a => FireOK k s p.2.1 a ∧ 0 < a.life ∧ Source8 k s u p a ∧
          (a.life ≠ ⊤ → Realized k s u (afterFire p a)))
        (Q := fun n a => FireOK k s (q n).2.1 a ∧ 0 < a.life ∧ Source8 k s (v n) (q n) a ∧
          (a.life ≠ ⊤ → Realized k s (v n) (afterFire (q n) a)))
        (FireRealized hk h.travel.good h.real hr)
        (fun n => FireRealized hk (h.travel.goods n) (h.reals n) (hqr n)) ?_
      intro a ha m hmm b hb' ε he hal
      have h' := JourneySub h hmm
      by_cases ht : a.life = ⊤
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := EndTop h' hk hr ha.1 (fun j => (hb' j).1) ha.2.2.1
          (fun j => (hb' j).2.2.1) he hal ht
        exact TerminalTest hk h1 h2 h3 h4 h5 h6 N hc hm hb
      · obtain ⟨hlt, M', hM⟩ := ContinueFire h' hk hr ha.1 (fun j => (hb' j).1) ha.2.2.1
          (fun j => (hb' j).2.2.1) he hal ha.2.1 ht (ha.2.2.2 ht) (fun j hj => (hb' j).2.2.2 hj)
        have hlim := IH hM (by omega)
        exact (tendsto_add_atTop_iff_nat (f := fun j =>
          passValue k s N (downTest8 k s (v (m j)) φ) (afterFire (q (m j)) (b j))) M').1 hlim
    · refine LiftWalk hk h.travel hr N (hT u) (fun n => hT (v n)) hm (hB u) (fun n => hB (v n)) ?_
      by_cases he : p.2.1.sites s ∩ s.ray = ∅
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := EndRay h hk hr he
        exact TerminalTest hk h1 h2 h3 h4 h5 h6 N hc hm hb
      · obtain ⟨hlt, M', hM⟩ := ContinueLine h hk hr (Set.nonempty_iff_ne_empty.2 he)
        have hlim := IH hM (by omega)
        exact (tendsto_add_atTop_iff_nat (f := fun n =>
          passValue k s N (downTest8 k s (v n) φ) (afterWalk k s (q n))) M').1 hlim

end IGBlueprint.Lib.N8_1StageAlign
