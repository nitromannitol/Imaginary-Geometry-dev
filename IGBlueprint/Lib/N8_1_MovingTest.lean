import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_2From73
import IGBlueprint.Lib.N8_2Couple
import IGBlueprint.Lib.N8_1_ValueLimit
/-! 8.1/110: the continuation value is continuous in the cursor and the test chart jointly. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont
def mapped8 (φ : Curve → ℝ) (F : Chart8) (p : CodedCursor) : ℝ :=
  φ (p.2.2.2.map (foldChart F))

theorem measurable_mapped8 {φ : Curve → ℝ} (hc : Continuous φ) (H : Chart8) :
    Measurable (mapped8 φ H) :=
  ((hc.comp N8_2FoldRead.continuous_foldRead).comp
    (continuous_const.prodMk continuous_id : Continuous fun C : Curve => (H, C))).measurable.comp
    (measurable_snd.comp (measurable_snd.comp measurable_snd))

theorem abs_mapped8_le {φ : Curve → ℝ} {M : ℝ} (hb : ∀ C, |φ C| ≤ M) (H : Chart8)
    (x : CodedCursor) : |mapped8 φ H x| ≤ M := hb _

theorem tendsto_mapped8 {φ : Curve → ℝ} (hc : Continuous φ) {H : ℕ → Chart8} {F : Chart8}
    {c : ℕ → CodedCursor} {c0 : CodedCursor} (h1 : Tendsto H atTop (𝓝 F))
    (h2 : Tendsto (fun n => (c n).2.2.2) atTop (𝓝 c0.2.2.2)) :
    Tendsto (fun n => mapped8 φ (H n) (c n)) atTop (𝓝 (mapped8 φ F c0)) := by
  have h := (N8_2FoldRead.continuous_foldRead.tendsto (F, c0.2.2.2)).comp (h1.prodMk_nhds h2)
  unfold mapped8
  exact (hc.tendsto _).comp h

set_option maxHeartbeats 1000000 in
attribute [local irreducible] mapped8 sampleStage N42_1WordReads.rewordC N62_4.activeCode in
theorem MovingTest {k : ℝ} {s : Side} (hk : ordinary k) {p : CodedCursor} {q : ℕ → CodedCursor}
    (h : Travels k s p q) (N : ℕ) {F : Chart8} {G : ℕ → Chart8} (hg : Tendsto G atTop (𝓝 F))
    {φ : Curve → ℝ} (hc : Continuous φ) {M : ℝ} (hm : 0 ≤ M) (hb : ∀ C, |φ C| ≤ M) :
    Tendsto (fun n => passValue k s N (mapped8 φ (G n)) (q n)) atTop
      (𝓝 (passValue k s N (mapped8 φ F) p)) := by
  have hmeas : ∀ H : Chart8, Measurable (mapped8 φ H) := fun H => measurable_mapped8 hc H
  have hbb : ∀ (H : Chart8) (x : CodedCursor), |mapped8 φ H x| ≤ M := fun H x => abs_mapped8_le hb H x
  have zero : ∀ (H : Chart8) (x : CodedCursor),
      passValue k s 0 (mapped8 φ H) x = mapped8 φ H x := fun H x =>
    (PassValueMeas (k:=k) hk s 0 (hmeas H) hm (hbb H)).2.2.2.2 x
  have done : ∀ (H : Chart8) (N : ℕ) (x : CodedCursor), x.2.2.1 = true →
      passValue k s N (mapped8 φ H) x = mapped8 φ H x := fun H N x hx =>
    (PassValueMeas (k:=k) hk s N (hmeas H) hm (hbb H)).2.2.2.1 x hx
  have lim : ∀ (H : ℕ → Chart8) (c : ℕ → CodedCursor) (c0 : CodedCursor),
      Tendsto H atTop (𝓝 F) → Tendsto (fun n => (c n).2.2.2) atTop (𝓝 c0.2.2.2) →
      Tendsto (fun n => mapped8 φ (H n) (c n)) atTop (𝓝 (mapped8 φ F c0)) := fun H c c0 h1 h2 =>
    tendsto_mapped8 hc h1 h2
  induction N generalizing p q G with
  | zero =>
    have e : (fun n => passValue k s 0 (mapped8 φ (G n)) (q n)) =
        fun n => mapped8 φ (G n) (q n) := funext fun n => zero _ _
    rw [e, zero F p]
    exact lim G q p hg h.pasts
  | succ N IH =>
    by_cases hr : p.2.1.ready
    · obtain ⟨hready, -, -⟩ := pass_cases (k:=k) h.good h.goods h.moving
      have hqr : ∀ n, (q n).2.1.ready := fun n => (hready n).2 hr
      refine LiftFire hk h hr N (hmeas F) (fun n => hmeas (G n)) hm (hbb F) (fun n => hbb (G n))
        (P := fun a => FireOK k s p.2.1 a ∧ 0 < a.life)
        (Q := fun n a => FireOK k s (q n).2.1 a ∧ 0 < a.life)
        ((FireLaw hk h.good hr).2.and (N6_2Assembly.ae_life_pos hk hr))
        (fun n => (FireLaw hk (h.goods n) (hqr n)).2.and (N6_2Assembly.ae_life_pos hk (hqr n))) ?_
      intro a ha m hmm b hb' ε he hal
      have h' := TravelSub h hmm
      have hg' : Tendsto (fun j => G (m j)) atTop (𝓝 F) := hg.comp hmm
      by_cases ht : a.life = ⊤
      · obtain ⟨hpast, hdone, hdones⟩ := FirePieces h' ha.1 (fun j => (hb' j).1) he hal
        rw [done F N _ (hdone.2 ht)]
        have e : (fun j => passValue k s N (mapped8 φ (G (m j))) (afterFire (q (m j)) (b j))) =
            fun j => mapped8 φ (G (m j)) (afterFire (q (m j)) (b j)) :=
          funext fun j => done _ N _ ((hdones j).2 ht)
        rw [e]
        exact lim _ _ _ hg' hpast
      · obtain ⟨M', hM⟩ := FiniteTravel hk h' ha.1 (fun j => (hb' j).1) ha.2 ht he hal
        have hlim := IH (G := fun j => G (m (j+M'))) hM (hg'.comp (tendsto_add_atTop_nat M'))
        exact (tendsto_add_atTop_iff_nat
          (f := fun j => passValue k s N (mapped8 φ (G (m j))) (afterFire (q (m j)) (b j))) M').1 hlim
    · refine LiftWalk hk h hr N (hmeas F) (fun n => hmeas (G n)) hm (hbb F) (fun n => hbb (G n)) ?_
      by_cases he : p.2.1.sites s ∩ s.ray = ∅
      · obtain ⟨hdone, hdones, hpast⟩ := WalkRay h hk hr he
        rw [done F N _ hdone]
        have e : (fun n => passValue k s N (mapped8 φ (G n)) (afterWalk k s (q n))) =
            fun n => mapped8 φ (G n) (afterWalk k s (q n)) :=
          funext fun n => done _ N _ (hdones n)
        rw [e]
        exact lim _ _ _ hg hpast
      · obtain ⟨M', hM⟩ := WalkLine h hk hr (Set.nonempty_iff_ne_empty.2 he)
        have hlim := IH (G := fun j => G (j+M')) hM (hg.comp (tendsto_add_atTop_nat M'))
        exact (tendsto_add_atTop_iff_nat
          (f := fun n => passValue k s N (mapped8 φ (G n)) (afterWalk k s (q n))) M').1 hlim

end IGBlueprint.Lib.N8_1StageAlign
