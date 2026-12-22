import IGBlueprint.Lib.N8_1_ValueLimit
/-! 8.4: continuity of the finite-step pass value along travelling data, for tests of the whole
final state (chart code, word, curve), not only of the curve. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

/-- A test of coded states that is continuous along converging charts, curves and moving words. -/
def StateContinuous (Φ : CodedCursor → ℝ) : Prop :=
  ∀ (p : CodedCursor) (q : ℕ → CodedCursor), PassMoving p.2.1 (fun n => (q n).2.1) →
    Tendsto (fun n => (q n).1) atTop (𝓝 p.1) →
    Tendsto (fun n => (q n).2.2.2) atTop (𝓝 p.2.2.2) →
    Tendsto (fun n => Φ (q n)) atTop (𝓝 (Φ p))

theorem StateLimit {k : ℝ} {s : Side} {p : CodedCursor} {q : ℕ → CodedCursor}
    (hk : ordinary k) (h : Travels k s p q) (N : ℕ)
    {Φ : CodedCursor → ℝ} (hm : Measurable Φ) (hΦ : StateContinuous Φ) {C : ℝ} (hC : 0 ≤ C)
    (hbb : ∀ x, |Φ x| ≤ C) :
    Tendsto (fun n => passValue k s N Φ (q n)) atTop (𝓝 (passValue k s N Φ p)) := by
  have zero : ∀ x : CodedCursor, passValue k s 0 Φ x = Φ x := fun x =>
    (PassValueMeas (k:=k) hk s 0 hm hC hbb).2.2.2.2 x
  have done : ∀ (M : ℕ) (x : CodedCursor), x.2.2.1 = true →
      passValue k s M Φ x = Φ x := fun M x hx =>
    (PassValueMeas (k:=k) hk s M hm hC hbb).2.2.2.1 x hx
  induction N generalizing p q with
  | zero =>
    have e : (fun n => passValue k s 0 Φ (q n)) = fun n => Φ (q n) :=
      funext fun n => zero (q n)
    rw [e, zero p]
    exact hΦ p q h.moving h.charts h.pasts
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
        have e : (fun j => passValue k s N Φ (afterFire (q (m j)) (b j))) =
            fun j => Φ (afterFire (q (m j)) (b j)) :=
          funext fun j => done N _ ((hdones j).2 ht)
        rw [e]
        have hfire : ∀ (x : CodedCursor) (c : Stage), c.life = ⊤ →
            (afterFire x c).1 = x.1 ∧ (afterFire x c).2.1 = x.2.1 := by
          intro x c hc
          simp [afterFire, hc]
        have hlife : ∀ j, (b j).life = ⊤ := by
          intro j
          have h1 := (hdones j).2 ht
          by_contra hne
          simp [afterFire, hne] at h1
        refine hΦ (afterFire p a) _ ?_ ?_ hpast
        · have e1 : (fun j => (afterFire (q (m j)) (b j)).2.1) = fun j => (q (m j)).2.1 :=
            funext fun j => (hfire _ _ (hlife j)).2
          rw [(hfire p a ht).2, e1]
          exact h'.moving
        · have e2 : (fun j => (afterFire (q (m j)) (b j)).1) = fun j => (q (m j)).1 :=
            funext fun j => (hfire _ _ (hlife j)).1
          rw [(hfire p a ht).1, e2]
          exact h'.charts
      · obtain ⟨M, hM⟩ := FiniteTravel hk h' ha.1 (fun j => (hb' j).1) ha.2 ht he hal
        have hlim := IH hM
        exact (tendsto_add_atTop_iff_nat
          (f := fun j => passValue k s N Φ (afterFire (q (m j)) (b j))) M).1 hlim
    · refine LiftWalk hk h hr N hm (fun _ => hm) hC hbb (fun _ => hbb) ?_
      by_cases he : p.2.1.sites s ∩ s.ray = ∅
      · obtain ⟨hdone, hdones, hpast⟩ := WalkRay h hk hr he
        rw [done N _ hdone]
        have e : (fun n => passValue k s N Φ (afterWalk k s (q n))) =
            fun n => Φ (afterWalk k s (q n)) :=
          funext fun n => done N _ (hdones n)
        rw [e]
        have hw : ∀ x : CodedCursor, x.2.1.sites s ∩ s.ray = ∅ →
            (afterWalk k s x).1 = x.1 ∧ (afterWalk k s x).2.1 = x.2.1 := by
          intro x hx
          unfold afterWalk
          rw [if_pos hx]
          exact ⟨rfl, rfl⟩
        have hen : ∀ n, (q n).2.1.sites s ∩ s.ray = ∅ := fun n =>
          ((pass_cases (k:=k) h.good h.goods h.moving).2.1 n).2 he
        refine hΦ (afterWalk k s p) _ ?_ ?_ hpast
        · have e1 : (fun n => (afterWalk k s (q n)).2.1) = fun n => (q n).2.1 :=
            funext fun n => (hw _ (hen n)).2
          rw [(hw p he).2, e1]
          exact h.moving
        · have e2 : (fun n => (afterWalk k s (q n)).1) = fun n => (q n).1 :=
            funext fun n => (hw _ (hen n)).1
          rw [(hw p he).1, e2]
          exact h.charts
      · obtain ⟨M, hM⟩ := WalkLine h hk hr (Set.nonempty_iff_ne_empty.2 he)
        have hlim := IH hM
        exact (tendsto_add_atTop_iff_nat
          (f := fun n => passValue k s N Φ (afterWalk k s (q n))) M).1 hlim

end IGBlueprint.Lib.N8_1StageAlign
