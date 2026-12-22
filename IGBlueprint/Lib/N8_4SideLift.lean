import IGBlueprint.Lib.N8_1_LiftFire
import IGBlueprint.Lib.N8_1_LiftWalk
import IGBlueprint.Lib.N8_1_WalkRay
import IGBlueprint.Lib.N8_4SideFire

/-! 8.4: lifting a fire or a walk through the pass value (copies of 8.1 lemmas). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont
open InteractingSLE.MartChar.RealFlow

theorem side_LiftFire {k : ℝ} {s : Side} {p : CodedCursor} {q : ℕ → CodedCursor}
    (hk : ordinary k) (h : SideTravels k s p q) (hr : p.2.1.ready) (N : ℕ)
    {f : CodedCursor → ℝ} {g : ℕ → CodedCursor → ℝ}
    (hf : Measurable f) (hg : ∀ n, Measurable (g n)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, |f x| ≤ C) (hd : ∀ n x, |g n x| ≤ C)
    {P : Stage → Prop} {Q : ℕ → Stage → Prop}
    (hp : ∀ᵐ a ∂stageLaw k p.2.1, P a)
    (hq : ∀ n, ∀ᵐ a ∂stageLaw k (q n).2.1, Q n a)
    (hl : ∀ a, P a → ∀ (m : ℕ → ℕ), Tendsto m atTop atTop → ∀ b : ℕ → Stage,
      (∀ j, Q (m j) (b j)) → ∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) →
      (∀ j, AlignAt p.2.1 (q (m j)).2.1 (ε j) a (b j)) →
      Tendsto (fun j => passValue k s N (g (m j)) (afterFire (q (m j)) (b j))) atTop
        (𝓝 (passValue k s N f (afterFire p a)))) :
    Tendsto (fun n => passValue k s (N+1) (g n) (q n)) atTop
      (𝓝 (passValue k s (N+1) f p)) := by
  obtain ⟨hready, -, hmove⟩ := side_pass_cases hk h.good h.goods h.moving
  obtain ⟨hM, hS⟩ := hmove hr
  have hqr : ∀ n, (q n).2.1.ready := fun n => (hready n).2 hr
  rw [FireValue hk h.good h.live hr N hf hC hb]
  have e : (fun n => passValue k s (N+1) (g n) (q n)) = fun n =>
      ∫ a, passValue k s N (g n) (afterFire (q n) a) ∂stageLaw k (q n).2.1 :=
    funext fun n => FireValue hk (h.goods n) (h.lives n) (hqr n) N (hg n) hC (hd n)
  rw [e]
  have PV := PassValueMeas (k:=k) hk s N hf hC hb
  have PVg := fun n => PassValueMeas (k:=k) hk s N (hg n) hC (hd n)
  exact AlignedTests hk hM hS
    (f := fun a => passValue k s N f (afterFire p a))
    (g := fun n a => passValue k s N (g n) (afterFire (q n) a))
    (PV.2.1.comp (CursorMoves k s p).1)
    (fun n => (PVg n).2.1.comp (CursorMoves k s (q n)).1)
    hC (fun a => PV.2.2.1 _) (fun n a => (PVg n).2.2.1 _) hp hq hl

theorem side_LiftWalk {k : ℝ} {s : Side} {p : CodedCursor} {q : ℕ → CodedCursor}
    (hk : ordinary k) (h : SideTravels k s p q) (hr : ¬p.2.1.ready) (N : ℕ)
    {f : CodedCursor → ℝ} {g : ℕ → CodedCursor → ℝ}
    (hf : Measurable f) (hg : ∀ n, Measurable (g n)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, |f x| ≤ C) (hd : ∀ n x, |g n x| ≤ C)
    (hl : Tendsto (fun n => passValue k s N (g n) (afterWalk k s (q n))) atTop
      (𝓝 (passValue k s N f (afterWalk k s p)))) :
    Tendsto (fun n => passValue k s (N+1) (g n) (q n)) atTop
      (𝓝 (passValue k s (N+1) f p)) := by
  obtain ⟨hready, -, -⟩ := side_pass_cases hk h.good h.goods h.moving
  have hqr : ∀ n, ¬(q n).2.1.ready := fun n hn => hr ((hready n).1 hn)
  rw [WalkValue hk h.good h.live hr N hf hC hb]
  have e : (fun n => passValue k s (N+1) (g n) (q n)) = fun n =>
      passValue k s N (g n) (afterWalk k s (q n)) :=
    funext fun n => WalkValue hk (h.goods n) (h.lives n) (hqr n) N (hg n) hC (hd n)
  rw [e]
  exact hl

theorem side_WalkRay {k : ℝ} {s : Side} {p : CodedCursor} {q : ℕ → CodedCursor}
    (h : SideTravels k s p q) (hk : ordinary k) (hn : ¬p.2.1.ready)
    (he : p.2.1.sites s ∩ s.ray = ∅) :
    (afterWalk k s p).2.2.1 = true ∧
    (∀ n, (afterWalk k s (q n)).2.2.1 = true) ∧
    Tendsto (fun n => (afterWalk k s (q n)).2.2.2) atTop (𝓝 (afterWalk k s p).2.2.2) := by
  obtain ⟨-, hsi, -⟩ := side_pass_cases hk h.good h.goods h.moving
  have hen : ∀ n, (q n).2.1.sites s ∩ s.ray = ∅ := fun n => (hsi n).2 he
  have hw : ∀ c : CodedCursor, c.2.1.sites s ∩ s.ray = ∅ →
      (afterWalk k s c).2.2.1 = true ∧
      (afterWalk k s c).2.2.2 = c.2.2.2.join (mapCurve c.1 (alongRay s)) := by
    intro c hc
    unfold afterWalk
    rw [if_pos hc]
    exact ⟨rfl,rfl⟩
  refine ⟨(hw p he).1,fun n => (hw _ (hen n)).1,?_⟩
  have e : (fun n => (afterWalk k s (q n)).2.2.2) =
      fun n => (q n).2.2.2.join (mapCurve (q n).1 (alongRay s)) := by
    funext n; exact (hw _ (hen n)).2
  rw [e, (hw p he).2]
  exact side_PieceLimit h tendsto_const_nhds (alongRay_trace_subset s)
    (fun _ => alongRay_trace_subset s) (alongRay_start s) (fun _ => alongRay_start s)

end IGBlueprint.Lib.N8_1StageAlign
