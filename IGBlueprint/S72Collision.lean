import IGBlueprint.S72CollisionData
import IGBlueprint.Lib.N72_3FinEnd
import IGBlueprint.Lib.N33_2_MarkedSplit
import IGBlueprint.S34Inward
import IGBlueprint.S34Cells
import IGBlueprint.S25Interior
import IGBlueprint.S35Targets
import IGBlueprint.S42First
import IGBlueprint.S46Strip
import IGBlueprint.Lib.N72_4FinFstTop
import IGBlueprint.Lib.N72_5Fin
import IGBlueprint.Lib.N72_7FinTop
import IGBlueprint.Lib.N72_8FinClosed

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
namespace ConeCollision

theorem _root_.IGBlueprint.n72_3 (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r)
    (hc : p.c < avoid p.K) :
    ∀ᵐ x ∂p.markedLaw, oriented p x fun q y =>
      ∃ d : ConeCollision, d.record q y := by
  exact (Lib.N72_3Fin.n72_3_of Lib.N33_2.MarkedSplit n34_2 n34_3 n34_4 n25_6 n35_3 n42_2 n46_1) p hp hr hc

theorem _root_.IGBlueprint.n72_4 (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r)
    (hc : p.c < avoid p.K) :
    Conditional p.markedLaw (fun x => x.1.record p.markedWord (collisionTime p x)) id
      (fun _ J => ∀ (z : ℕ → ℝ), DenseRange z → ∀ (E : Region) (T : TestFamily),
        MeasurableSet T → (∀ W : Word, W.ready → ∀ᵐ u ∂paired (dual p.K) W, (W,u) ∈ T) →
        ∀ᵐ x ∂J, oriented p x fun q y =>
          ∃ d : ConeCollision, d.record q y ∧
            (∀ s j, 1 ≤ j → (q.r = q.a₀ → s = .left → j ≠ 1) →
              (d.trueVisits s j).Nonempty → gap q s j ∈ Ioo 0 (2*lam q.K) ∧
                StrictAntiOn (d.reading s) (d.trueVisits s j)) ∧
            (q.a₀ < q.r →
              (1 : ℝ) ∈ closure {t ∈ Ioo (0 : ℝ) 1 |
                (d.walls .left).run t ∈ realPt '' Ioo 0 (1+d.foot)}) ∧
            (harmonicNullIn d.chart (toFrame p x E) →
              d.projection (realPt d.foot) ∉ toFrame p x E ∧
              ∀ s j t, 1 ≤ j → d.excursionRecord s j t →
                d.projection ((d.walls s).run t) ∉ toFrame p x E) ∧
            (∀ s j t, 1 ≤ j → 0 < gap q s j → d.excursionRecord s j t →
              d.ordinaryRecord q T s j t) ∧
            d.denseProbes q T z) := by
  exact (Lib.N72_4Fin.n72_4_of Lib.N33_2.MarkedSplit n34_2 n34_3 n34_4 n25_6 n35_3 n42_2 n46_1) p hp hr hc

theorem _root_.IGBlueprint.n72_5 (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r)
    (hc : p.c < avoid p.K) (T : WalkTests) (hT : T.Full (dual p.K)) :
    ∀ᵐ x ∂p.markedLaw, oriented p x fun q y =>
      ∃ d : ConeCollision, d.record q y ∧ d.OldLap T q y := by
  exact (Lib.N72_5Fin.n72_5_of_inputs Lib.N33_2.MarkedSplit n34_2 n34_3 n34_4 n25_6 n35_3 n42_2 n46_1) p hp hr hc T hT

/-- The first half is stated for every test of the walks, as in 72.5 and 72.7. It also says that
the chosen pair of banks has its shape, as in 72.0. -/
theorem _root_.IGBlueprint.n72_6 (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r)
    (hc : p.c < avoid p.K) :
    (∀ T : WalkTests, T.Full (dual p.K) → ∀ᵐ x ∂p.markedLaw,
      p.shape x (p.banks x) ∧ (∃! C, joinsAt p x C) ∧
      oriented p x fun q y => ∃ d : ConeCollision, d.record q y ∧ d.OldLap T q y ∧
        d.glued q y ∧ joinsAt q y d.disk ∧ ∀ C, joinsAt q y C → C = d.disk) ∧
    Conditional p.markedLaw p.banks id
      (fun Z J => p.componentLaw Z J ∧
        ∀ᵐ x ∂J, ∀ B, joinsAt p x B → ∀ C ∈ Z.disks,
          B.prior C (p.lift x) → ∃ f : RoundCell, CriticalComponentLaw p Z C f J) := by
  exact (Lib.N72_8Fin.n72_6_top Lib.N33_2.MarkedSplit n34_2 n34_3 n34_4 n25_6 n35_3 n42_2 n46_1) p hp hr hc

theorem _root_.IGBlueprint.n72_7 (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r)
    (hc : p.c < avoid p.K) (T : WalkTests) (hT : T.Full (dual p.K)) :
    ∀ᵐ x ∂p.markedLaw, oriented p x fun p x =>
      ∃ d : ConeCollision, d.record p x ∧ d.OldLap T p x ∧ d.glued p x ∧
      let Z := p.banks x
      let F := coneProjection
      let q := d.embed (realPt d.foot)
      (∃ t ∈ Ioo (0 : ℝ) 1, (Z .right).run t = q ∧ p.Visit T x .right (Z .right) t) ∧
      (crit p.K < p.c → ∃ s t, t ∈ Ioo (0 : ℝ) 1 ∧ (Z s).run t = d.lap.start ∧
        F d.lap.start ∈ disc ∧ p.Visit T x s (Z s) t) ∧
      (p.c = crit p.K →
        ∃ t ∈ Ioo (0 : ℝ) 1, (Z .left).run t = d.lap.start ∧
          p.Visit T x .left (Z .left) t ∧
          ∃ v ∈ Ioo (0 : ℝ) t, (Z .left).run v = d.embed (realPt (1+d.foot)) ∧
            ((Z .left).part v t).map F = (d.lap.between q d.lap.finish).map F) := by
  exact (Lib.N72_7Fin.n72_7_of Lib.N33_2.MarkedSplit n34_2 n34_3 n34_4 n25_6 n35_3 n42_2 n46_1) p hp hr hc T hT

/-- The banks start as the source rays and follow the walks of their angles. Their exits from
windows are local: on one almost sure set for all windows, and with a measurable map for each. -/
theorem _root_.IGBlueprint.n72_8 (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r) :
    (∀ T : WalkTests, T.Full (dual p.K) → ∀ᵐ x ∂p.markedLaw,
      p.Germs x (p.banks x) ∧ ∀ s, p.Graph T x s (p.banks x s)) ∧
    Recovers p.markedLaw p.signed p.banks ∧
    (∃ G : Set DiskPair, (∀ᵐ x ∂p.markedLaw, x ∈ G) ∧
      ∀ (U : Window) (s : Side), ∀ x ∈ G, ∀ y ∈ G,
        restrictField (U ⊓ dWin) (p.signed x) = restrictField (U ⊓ dWin) (p.signed y) →
          p.exitCode U s x = p.exitCode U s y) ∧
    ∀ (U : Window) (s : Side),
      Recovers p.markedLaw (fun x => restrictField (U ⊓ dWin) (p.signed x)) (p.exitCode U s) := by
  exact (Lib.N72_8Fin.n72_8_top Lib.N33_2.MarkedSplit n34_2 n34_3 n34_4 n25_6 n35_3 n42_2 n46_1) p hp hr

end ConeCollision
end IGBlueprint
