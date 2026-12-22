import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_2Couple
import IGBlueprint.Lib.N8_1_PassValueMeas
import IGBlueprint.Lib.N8_1_FireLaw
import IGBlueprint.Lib.N8_1_WalkLine
import IGBlueprint.Lib.N8_1_WalkRay
import IGBlueprint.Lib.N8_1_FirePieces
import IGBlueprint.Lib.N8_1_LiftFire
import IGBlueprint.Lib.N8_1_LiftWalk
import IGBlueprint.Lib.N8_1_FiniteTravel
/-! 8.1/54: continuity of the finite-step pass value along travelling data. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

def arcTest (φ : Curve → ℝ) (p : CodedCursor) := φ p.2.2.2

theorem measurable_arcTest {φ : Curve → ℝ} (hφ : Continuous φ) : Measurable (arcTest φ) :=
  hφ.measurable.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))

theorem ValueLimit {k : ℝ} {s : Side} {p : CodedCursor} {q : ℕ → CodedCursor}
    (hk : ordinary k) (h : Travels k s p q) (N : ℕ)
    {φ : Curve → ℝ} (hφ : Continuous φ) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |φ x| ≤ C) :
    Tendsto (fun n => passValue k s N (arcTest φ) (q n)) atTop
      (𝓝 (passValue k s N (arcTest φ) p)) := by
  have hm := measurable_arcTest hφ
  have hbb : ∀ x : CodedCursor, |arcTest φ x| ≤ C := fun x => hb _
  have zero : ∀ x : CodedCursor, passValue k s 0 (arcTest φ) x = arcTest φ x := fun x =>
    (PassValueMeas (k:=k) hk s 0 hm hC hbb).2.2.2.2 x
  have done : ∀ (M : ℕ) (x : CodedCursor), x.2.2.1 = true →
      passValue k s M (arcTest φ) x = arcTest φ x := fun M x hx =>
    (PassValueMeas (k:=k) hk s M hm hC hbb).2.2.2.1 x hx
  induction N generalizing p q with
  | zero =>
    have e : (fun n => passValue k s 0 (arcTest φ) (q n)) = fun n => φ (q n).2.2.2 :=
      funext fun n => zero (q n)
    rw [e, zero p]
    exact (hφ.tendsto _).comp h.pasts
  | succ N IH =>
    by_cases hr : p.2.1.ready
    · obtain ⟨hready, -, -⟩ := pass_cases (k:=k) h.good h.goods h.moving
      have hqr : ∀ n, (q n).2.1.ready := fun n => (hready n).2 hr
      refine LiftFire hk h hr N hm (fun _ => hm) hC hbb (fun _ => hbb)
        (P := fun a => FireOK k s p.2.1 a ∧ 0 < a.life)
        (Q := fun n a => FireOK k s (q n).2.1 a ∧ 0 < a.life)
        ((FireLaw hk h.good hr).2.and (N6_2Assembly.ae_life_pos hk hr))
        (fun n => (FireLaw hk (h.goods n) (hqr n)).2.and (N6_2Assembly.ae_life_pos hk (hqr n))) ?_
      intro a ha m hmm b hb' ε he hal
      have h' := TravelSub h hmm
      by_cases ht : a.life = ⊤
      · obtain ⟨hpast, hdone, hdones⟩ := FirePieces h' ha.1 (fun j => (hb' j).1) he hal
        rw [done N _ (hdone.2 ht)]
        have e : (fun j => passValue k s N (arcTest φ) (afterFire (q (m j)) (b j))) =
            fun j => φ (afterFire (q (m j)) (b j)).2.2.2 :=
          funext fun j => done N _ ((hdones j).2 ht)
        rw [e]
        exact (hφ.tendsto _).comp hpast
      · obtain ⟨M, hM⟩ := FiniteTravel hk h' ha.1 (fun j => (hb' j).1) ha.2 ht he hal
        have hlim := IH hM
        exact (tendsto_add_atTop_iff_nat
          (f := fun j => passValue k s N (arcTest φ) (afterFire (q (m j)) (b j))) M).1 hlim
    · refine LiftWalk hk h hr N hm (fun _ => hm) hC hbb (fun _ => hbb) ?_
      by_cases he : p.2.1.sites s ∩ s.ray = ∅
      · obtain ⟨hdone, hdones, hpast⟩ := WalkRay h hk hr he
        rw [done N _ hdone]
        have e : (fun n => passValue k s N (arcTest φ) (afterWalk k s (q n))) =
            fun n => φ (afterWalk k s (q n)).2.2.2 :=
          funext fun n => done N _ (hdones n)
        rw [e]
        exact (hφ.tendsto _).comp hpast
      · obtain ⟨M, hM⟩ := WalkLine h hk hr (Set.nonempty_iff_ne_empty.2 he)
        have hlim := IH hM
        exact (tendsto_add_atTop_iff_nat
          (f := fun n => passValue k s N (arcTest φ) (afterWalk k s (q n))) M).1 hlim

end IGBlueprint.Lib.N8_1StageAlign
