import IGBlueprint.S76LimitData

/-!
# Node 76.7: the steps

* `Turns L A`: for the curve `A` the rounded numbers of turns between the last visit of radius `j` and the first visit of radius `k` grow
  like `L / (2 pi)` times `log k`, for every lift of the argument and every `j > 0`.
* `TraceStep`: almost every whole-plane trace has this property with the rate of 76.9.
* `Reverse`: the reversal of 76.6 for `q < 4`, first identity only.
* `assembly`: the reversed curve has the same law, so it has the same property almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N76_7Fin
open IGBlueprint

/-- The words of node 76.7. -/
def Goal : Prop :=
  ∀ q ρ μ : ℝ, q ∈ Ioo 0 4 → -2 < ρ →
    ∀ᵐ A ∂wpTrace q ρ μ, ∀ B ∈ ({A,invertedReverse A} : Set Curve),
      ∀ θ, B.argLift θ → ∀ j > 0,
        (∀ᶠ k in atTop, B.lastRadius j < B.firstRadius k) ∧
        Tendsto (fun k : ℝ => (ρ+2)*lam q*(roundedTurns B θ j k : ℝ)/Real.log k)
          atTop (𝓝 (Real.sqrt q*μ))


/-- The turns of a curve have the rate `L`. -/
def Turns (L : ℝ) (B : Curve) : Prop :=
  ∀ θ, B.argLift θ → ∀ j > 0,
    (∀ᶠ k in atTop, B.lastRadius j < B.firstRadius k) ∧
    Tendsto (fun k : ℝ => (roundedTurns B θ j k : ℝ)/Real.log k) atTop (𝓝 (L/fullTurn))

def TraceStep : Prop :=
  ∀ q ρ μ : ℝ, 0 < q → q < 4 → -2 < ρ → ∀ᵐ A ∂wpTrace q ρ μ, Turns (2*q*μ/(ρ+2)) A

def Reverse : Prop :=
  ∀ q ρ μ : ℝ, 0 < q → q < 4 → -2 < ρ → (wpTrace q ρ μ).map invertedReverse = wpTrace q ρ μ

theorem assembly (hm : Measurable invertedReverse) (h1 : TraceStep) (h2 : Reverse) : Goal := by
  intro q ρ μ hq hρ
  have a1 := h1 q ρ μ hq.1 hq.2 hρ
  have a2 : ∀ᵐ A ∂wpTrace q ρ μ, Turns (2*q*μ/(ρ+2)) (invertedReverse A) := by
    refine ae_of_ae_map hm.aemeasurable ?_
    rw [h2 q ρ μ hq.1 hq.2 hρ]
    exact a1
  have hs : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq.1).ne'
  have hn : ρ+2 ≠ 0 := by linarith
  have key : ∀ B, Turns (2*q*μ/(ρ+2)) B → ∀ θ, B.argLift θ → ∀ j > 0,
        (∀ᶠ k in atTop, B.lastRadius j < B.firstRadius k) ∧
        Tendsto (fun k : ℝ => (ρ+2)*lam q*(roundedTurns B θ j k : ℝ)/Real.log k)
          atTop (𝓝 (Real.sqrt q*μ)) := by
    intro B hB θ hθ j hj
    obtain ⟨b1, b2⟩ := hB θ hθ j hj
    refine ⟨b1, ?_⟩
    have b3 := b2.const_mul ((ρ+2)*lam q)
    have e : (ρ+2)*lam q*(2*q*μ/(ρ+2)/fullTurn) = Real.sqrt q*μ := by
      have hl : lam q = π/Real.sqrt q := rfl
      have hp : (π : ℝ) ≠ 0 := Real.pi_ne_zero
      rw [hl]
      unfold fullTurn
      field_simp
      rw [Real.sq_sqrt hq.1.le]
    rw [e] at b3
    exact b3.congr fun k => (mul_div_assoc _ _ _).symm
  filter_upwards [a1, a2] with A c1 c2 B hB
  rcases hB with rfl | hB
  · exact key _ c1
  · rw [mem_singleton_iff.1 hB]; exact key _ c2

end IGBlueprint.Lib.N76_7Fin
