import IGBlueprint.Lib.N27_4PocketCut
import IGBlueprint.Lib.N4_6LandingDensity

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4CapBoundary IGBlueprint.N27_4HeldCut
open QuantumZipper (Hbar)

theorem pocket_return {e : Side} {Q : Stage} {P f : ℂ → ℂ} {a b : ℝ → ℂ}
    {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₁ t₀ : ℝ}
    (h : PocketCut e.opp.sign Q P f a b X φ s₁ t₀)
    {r : ℝ≥0} (hr : 0 < r) (hi : (Q.η r).im = 0) :
    NewRecord Q e.opp r ∧ ∀ l < r, ∃ u ∈ Ioc l r, NewRecord Q e.opp u ∧
      ∃ v, v < u ∧ ∀ w ∈ Ioo v u, (Q.η w).im ≠ 0 := by
  have hlife : (r : ℝ≥0∞) < Q.life := by rw [h.life]; exact ENNReal.coe_lt_top
  have hrec : NewRecord Q e.opp r := by
    obtain ⟨d, hd⟩ := h.simple.2.1 r hr hlife hi
    have hhit := h.hits r hr hi
    have hray : 0 < d.sign * (Q.η r).re := hd.2.1
    have hde : d = e.opp := by
      cases d <;> cases e <;> first
        | rfl
        | (exfalso; simp [Side.opp, Side.sign] at hray hhit; linarith)
    exact hde ▸ hd
  refine ⟨hrec, fun l hl => ?_⟩
  obtain ⟨y, hy, hland⟩ := N4_6LandingDensity.exists_landingEnd_after (w := Word.bare) (s := e.opp) (v := 0)
    h.gen h.cont h.zero h.simple hl hlife hi (fun x hx hx0 => by
      have hx' : 0 < x := lt_of_le_of_lt zero_le hx.1
      have hhit := h.hits x hx' hx0
      refine ⟨?_, ?_, ?_⟩
      · change 0 < e.opp.sign * (Q.η x).re; linarith
      · intro hm
        have h0 : (Q.η x).re = 0 := by
          have : IsEmpty (Fin Word.bare.left.length) := ⟨fun i => Nat.not_lt_zero _ i.2⟩
          have : IsEmpty (Fin Word.bare.right.length) := ⟨fun i => Nat.not_lt_zero _ i.2⟩
          unfold Word.marks InteractingSLE.forceJumpSet at hm
          simpa [Set.range_eq_empty] using hm
        rw [h0, mul_zero] at hhit
        exact absurd hhit (by norm_num)
      · have he : Word.bare.atSide e.opp = [] := by cases e <;> rfl
        unfold Word.cum
        rw [he]
        simp)
  exact ⟨y, hy, hland.2.1, hland.2.2.2.2⟩

end IGBlueprint.Lib.N27_4
