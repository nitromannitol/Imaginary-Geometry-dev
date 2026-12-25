import MoT.LevRegenDef
import MoT.LevTreeDef

/-! # Definitions and lemmas for `LevGood` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Lev

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]

/-! ## Good paths -/

/-- A good path: what the looptree needs from the path, without probability. -/
structure IsGoodPath (x : ℝ≥0 → ℝ) : Prop where
  cadlag : IsCadlag x
  zero : x 0 = 0
  up : ∀ t, 0 ≤ jump x t
  unbdd : ¬ BddBelow (range x)
  /-- the path goes below its value immediately after each jump -/
  fall : ∀ r ∈ jumps x, ∀ ε, 0 < ε → infOn x r (r + ε) < x r
  /-- strict pre-jump inequality: no jump starts at an infimum over a past interval -/
  strict : ∀ r ∈ jumps x, ∀ a, a < r → sInf (x '' Ico a r) < Function.leftLim x r
  /-- (vertical) -/
  vertical : ∀ t, HasSum (fun r : jumps x => height x r t) (x t - infOn x 0 t)

/-- Test: the path `-t` is good. Its looptree is the line alone. -/
theorem isGoodPath_neg : IsGoodPath fun t => -(t : ℝ) := by
  have hc : Continuous fun t : ℝ≥0 => -(t : ℝ) := by fun_prop
  have hj : ∀ t, jump (fun t : ℝ≥0 => -(t : ℝ)) t = 0 := fun t => by
    rw [jump, hc.continuousWithinAt.leftLim_eq, sub_self]
  have he : ∀ r, r ∉ jumps fun t : ℝ≥0 => -(t : ℝ) := fun r hr => by
    have : 0 < jump (fun t : ℝ≥0 => -(t : ℝ)) r := hr
    exact absurd this (by rw [hj]; exact lt_irrefl _)
  refine ⟨hc.isCadlag, by simp, fun t => (hj t).ge, ?_, fun r hr => (he r hr).elim, fun r hr => (he r hr).elim, fun t => ?_⟩
  · rintro ⟨m, hm⟩
    have := hm ⟨⟨|m| + 1, by positivity⟩, rfl⟩
    change m ≤ -(|m| + 1) at this
    linarith [neg_abs_le m]
  · have : IsEmpty (jumps fun t : ℝ≥0 => -(t : ℝ)) := ⟨fun r => he r r.2⟩
    have h : infOn (fun t : ℝ≥0 => -(t : ℝ)) 0 t = -(t : ℝ) := by
      refine IsLeast.csInf_eq ⟨⟨t, ⟨bot_le, le_rfl⟩, rfl⟩, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      exact neg_le_neg (NNReal.coe_le_coe.2 hs.2)
    simp only [h, sub_self]
    exact hasSum_empty

/-! ## Lemma 2.2 with jumps -/

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The mark of the gap `v` for an observed process with jumps: the increment path, with the value at the closing time, and the lifetime. -/
def gapMarkD (ℓ : ℝ≥0 → ℝ≥0) (x : ℝ≥0 → E) (v : ℝ≥0) : (ℝ≥0 → E) × ℝ≥0 :=
  (piece x (invL ℓ v) (invR ℓ v), invR ℓ v - invL ℓ v)

end MoT.Lev
