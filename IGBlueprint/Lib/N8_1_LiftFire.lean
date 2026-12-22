import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_2Couple
import IGBlueprint.Lib.N8_1_AlignedTests
import IGBlueprint.Lib.N8_1_PassValueMeas
import IGBlueprint.Lib.N8_1_CursorMoves
import IGBlueprint.Lib.N8_1_FireValue
import IGBlueprint.Lib.N8_1_TravelSub
/-! 8.1/51: the continuation limit at a fired step. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

theorem LiftFire {k : ℝ} {s : Side} {p : CodedCursor} {q : ℕ → CodedCursor}
    (hk : ordinary k) (h : Travels k s p q) (hr : p.2.1.ready) (N : ℕ)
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
  obtain ⟨hready, -, hmove⟩ := pass_cases (k:=k) h.good h.goods h.moving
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

end IGBlueprint.Lib.N8_1StageAlign
