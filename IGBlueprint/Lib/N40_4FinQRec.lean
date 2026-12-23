import IGBlueprint.Lib.N40_4FinQSet

/-!
# Node 40.4: the own tests in a fibre

`Fb.test`: one own test which stops the held path exactly at the next change of the ray. `Fb.tests`: the sequence of the tests, by recursion
(the own state before the piece `i` depends on the first `i` tests only).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_4Fin (Fair ins)

variable {p : Seed} {u : StrictPlan} {l : Lens} {d : Walls} {i n : ℕ} {T T' : ℕ → OwnTest} {μ : Measure PlaneField} {h : PlaneField}

/-- The test `X` is right for the piece `i`. -/
def Rgt (u : StrictPlan) (p : Seed) (l : Lens) (T : ℕ → OwnTest) (i : ℕ) (X : OwnTest) (h : PlaneField) : Prop :=
  i ≤ (marks u p l h).length → Reached u p l h T i → Held u p l h T i →
    (i < (marks u p l h).length → ∃ t : ℝ≥0, Stp u p l h T i t ∧ X (own u p l h T i).record (nxt u p l h T i) = t) ∧
    (i = (marks u p l h).length → X (own u p l h T i).record (nxt u p l h T i) = ⊤)

/-- **One own test.** -/
theorem Fb.test [IsFiniteMeasure μ] (F : Fb u p d l μ n) (hT : ∀ i, (T i).valid) (i : ℕ) :
    ∃ X : OwnTest, X.valid ∧ ∀ᵐ h ∂μ, Rgt u p l T i X h := by
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  obtain ⟨b, hb⟩ := F.ent
  have hq : ∀ᵐ h ∂μ, Nic u p d l h ∧ Fair p.q (ins u T (before u p l h)) (l.field p 0 h) ∧ beforeGap u p l h = b ∧
      (h ∈ Ev u p l T i → Stp u p l h T i (tim u p l T i h)) := by
    filter_upwards [F.nic, F.fair hT, F.bef, hb, tim_spec F hT i] with h a1 a2 a3 a4 a5
    subst a3; exact ⟨a1, a2, a4, a5⟩
  obtain ⟨X, h1, h2⟩ := own_test (F.pair hT i) (F.time hT i) (F.null hT i) hq fun ω ω' hS hS' q q' ht =>
    (gap_det F.plan F.lens q.1 q'.1 (q.2.2.1.trans q'.2.2.1.symm) q.2.1 q'.2.1 hS.1 hS.2.1 hS.2.2 hS'.1.le hS'.2.1 hS'.2.2
      (q.2.2.2 hS) ht).2 _ (q'.2.2.2 hS')
  refine ⟨X, h1, ?_⟩
  filter_upwards [h2, hq] with h a1 q hi hr hh
  refine ⟨fun hlt => ⟨_, q.2.2.2 ⟨hlt, hr, hh⟩, a1.1 ⟨hlt, hr, hh⟩⟩, fun he => a1.2 fun ω' hS' q' ht => ?_⟩
  exact (gap_det F.plan F.lens q'.1 q.1 (q'.2.2.1.trans q.2.2.1.symm) q'.2.1 q.2.1 hS'.1 hS'.2.1 hS'.2.2 hi hr hh
    (q'.2.2.2 hS') ht).1.ne he

theorem own_congr (e : ∀ j < i, T j = T' j) : own u p l h T i = own u p l h T' i := by
  unfold own
  congr 1
  exact List.map_congr_left fun j hj => by rw [e j (List.mem_range.1 hj)]

theorem rgt_congr (e : ∀ j < i, T j = T' j) {X : OwnTest} (H : Rgt u p l T i X h) : Rgt u p l T' i X h := by
  have h1 := own_congr (u := u) (p := p) (l := l) (h := h) e
  unfold Rgt Reached Held Stp nxt at H ⊢
  rwa [h1] at H

/-- **The own tests in a fibre.** -/
theorem Fb.tests [IsFiniteMeasure μ] (F : Fb u p d l μ n) : ∃ T : ℕ → OwnTest, (∀ i, (T i).valid) ∧ ∀ᵐ h ∂μ,
    ∀ i ≤ (marks u p l h).length, Reached u p l h T i → Held u p l h T i →
      (i < (marks u p l h).length → Reached u p l h T (i+1)) ∧
      (i = (marks u p l h).length → (own u p l h T (i+1)).done = true ∧
        (own u p l h T (i+1)).past = l.traversal (line u p h).packedLine) := by
  classical
  let V := {T : ℕ → OwnTest // ∀ i, (T i).valid}
  have hex : ∀ (T : V) (i : ℕ), ∃ X : OwnTest, X.valid ∧ ∀ᵐ h ∂μ, Rgt u p l T.1 i X h := fun T i => F.test T.2 i
  choose X hX hR using hex
  let G : ℕ → V := fun n => Nat.rec ⟨fun _ _ _ => ⊤, fun _ => valid_top⟩
    (fun m T => ⟨Function.update T.1 m (X T m), fun i => by
      rcases eq_or_ne i m with rfl | hne
      · rw [Function.update_self]; exact hX _ _
      · rw [Function.update_of_ne hne]; exact T.2 i⟩) n
  have hG : ∀ m, (G (m+1)).1 = Function.update (G m).1 m (X (G m) m) := fun _ => rfl
  have hGe : ∀ m j, j < m → (G m).1 j = (G (j+1)).1 j := by
    intro m j hj
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | rfl
      · rw [hG m, Function.update_of_ne h1.ne]; exact ih h1
      · rfl
  refine ⟨fun i => (G (i+1)).1 i, fun i => (G (i+1)).2 i, ?_⟩
  filter_upwards [F.nic, F.bef, F.fair (T := fun i => (G (i+1)).1 i) (fun i => (G (i+1)).2 i), ae_all_iff.2 fun i => hR (G i) i]
    with h N hb hF hr i hi h1 h2
  subst hb
  have h3 : Rgt u p l (fun i => (G (i+1)).1 i) i (X (G i) i) h := rgt_congr (hGe i) (hr i)
  have h4 : (G (i+1)).1 i = X (G i) i := by rw [hG]; exact Function.update_self ..
  obtain ⟨a1, a2⟩ := h3 hi h1 h2
  rw [← h4] at a1 a2
  exact gap_step F.plan F.lens N hF hi h1 h2 a1 a2

end IGBlueprint.Lib.N40_4Fin
