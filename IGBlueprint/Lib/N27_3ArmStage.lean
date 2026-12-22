import IGBlueprint.Lib.N27_1_StageOrder
import IGBlueprint.Lib.N27_1Pieces

/-!
# A later exhaustion stage of a regular ray (node 27.3, own arm)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1.Q025 IGBlueprint.Lib.N27_1.Q025.Items
open IGBlueprint.Lib.N27_1 (StageOrder)

/-- Piece 4b (stage): a later exhaustion stage holding the cut, the time `e` and a compact set. -/
theorem arm_stage (U : Window) (z : ℂ) (v : Ray) (hv : Transfer.regular U z v) (s e : ℝ) (n₀ : ℕ)
    (hs : s ≤ Ray.endTime (around U z) v n₀) (he : Ray.live (around U z) v e) {Q : Set ℂ}
    (hQ : IsCompact Q) (hQU : Q ⊆ points (around U z)) :
    ∃ m, n₀ ≤ m ∧ s < Ray.endTime (around U z) v m ∧ e ≤ Ray.endTime (around U z) v m ∧
      Q ⊆ points (exhauster (around U z) m) ∧ EqOn (v m).η (v n₀).η (Iic s) ∧
      EqOn (v m).U (v n₀).U (Iic s) ∧ EqOn (v m).X (v n₀).X (Iic s) := by
  obtain ⟨hex, hc, hr, -, -⟩ := hv
  set A := around U z with hA
  have hstep := fun n => StageOrder hex hc hr n
  have htime : Monotone fun n => Ray.endTime A v n :=
    monotone_nat_of_le_succ fun n => (hstep n).1.le
  have hrec : ∀ n m, n ≤ m → ∀ t ≤ Ray.endTime A v n, (v n).absolute t = (v m).absolute t := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m hm ih =>
        intro t ht
        exact (ih t ht).trans ((hstep m).2 t (ht.trans (htime hm)))
  have hwin : Monotone fun n => points (exhauster A n) :=
    monotone_nat_of_le_succ fun n => subset_closure.trans (hex.1 n).2.2
  have hcover : Q ⊆ ⋃ n, points (exhauster A n) := by
    rw [hex.2]
    exact hQU
  obtain ⟨n₂, hn₂⟩ := hQ.elim_directed_cover (fun n => points (exhauster A n))
    (fun n => (exhauster A n).2) hcover hwin.directed_le
  obtain ⟨n₁, hn₁⟩ := he
  set m := max (n₀ + 1) (max n₁ n₂) with hm
  have h0m : n₀ + 1 ≤ m := le_max_left _ _
  have h1m : n₁ ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have h2m : n₂ ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have h0 : n₀ ≤ m := (Nat.le_succ _).trans h0m
  have heq : ∀ t ≤ s, (v n₀).absolute t = (v m).absolute t := fun t ht =>
    hrec n₀ m h0 t (ht.trans hs)
  have hval : ∀ (f : PlaneRay → ℝ → ℂ), (∀ (a : PlaneRay) (t : ℝ), f (a.absolute t) t = f a t) →
      EqOn (f (v m)) (f (v n₀)) (Iic s) := by
    intro f hf t ht
    have h := congrArg (fun a : PlaneRay => f a t) (heq t ht)
    simp only [hf] at h
    exact h.symm
  refine ⟨m, h0, hs.trans_lt ((hstep n₀).1.trans_le (htime h0m)), hn₁.trans (htime h1m),
    hn₂.trans (hwin h2m), ?_, ?_, ?_⟩
  · exact hval (fun a t => a.η t) fun a t => by simp [PlaneRay.absolute]
  · intro t ht
    have h := congrArg (fun a : PlaneRay => a.U t) (heq t ht)
    simpa [PlaneRay.absolute] using h.symm
  · intro t ht
    have h := congrArg (fun a : PlaneRay => a.X t) (heq t ht)
    simpa [PlaneRay.absolute] using h.symm

end IGBlueprint.Lib.N27_3
